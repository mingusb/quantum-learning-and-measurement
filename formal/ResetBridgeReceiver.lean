import ResetBridgeComparison
import FisherReceiver

/-!
# Singular testers and arbitrary finite reading of their output

The complement of the output support is assigned to one of the outcomes.
No floor on the tester is needed.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

variable {n k Ω : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
  [Fintype Ω]

omit [DecidableEq k] in
lemma range_inverse (L : Matrix k n ℂ) :
    ∃ R : Matrix n k ℂ, L*R*L = L ∧ (L*R).IsHermitian := by
  obtain ⟨G,hG,_,he⟩ := commuting_inverse (posSemidef_conjTranspose_mul_self L).isHermitian
  refine ⟨G*Lᴴ,?_,?_⟩
  · have h : Lᴴ*(L*(G*Lᴴ)*L-L) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc
        (Lᴴ*L*G),he,sub_self]
    apply sub_eq_zero.mp
    apply conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul L (G*Lᴴ),Matrix.sub_mul,
      Matrix.mul_assoc,Matrix.mul_assoc _ Lᴴ,h,Matrix.mul_zero,Matrix.mul_zero,sub_self]
  · rw [Matrix.IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      hG.eq,Matrix.mul_assoc]

omit [DecidableEq k] in
lemma split_range {Y : Ω → Mat n} {L : Matrix k n ℂ} {R : Matrix n k ℂ}
    (hy : ∀ j, (Y j).PosSemidef) (hl : Lᴴ*L = ∑ j, Y j) (hr : L*R*L = L) (j : Ω) :
    Lᴴ * (Rᴴ * Y j * R) * L = Y j := by
  have hl' : L*(1-R*L) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hr,sub_self]
  let B := 1-R*L
  have hb : ∑ i, Bᴴ * Y i * B = 0 := by
    rw [← Matrix.sum_mul,← Matrix.mul_sum,← hl,Matrix.mul_assoc,Matrix.mul_assoc,hl',
      Matrix.mul_zero,Matrix.mul_zero]
  have he : Bᴴ * Y j * B = 0 := le_antisymm
    ((Finset.single_le_sum (f := fun i => Bᴴ * Y i * B)
      (fun i _ => ((hy i).conjTranspose_mul_mul_same B).nonneg)
      (Finset.mem_univ j)).trans_eq hb) ((hy j).conjTranspose_mul_mul_same B).nonneg
  have hs := null_compression (hy j) he
  unfold B at hs
  rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at hs
  have hs' := congrArg Matrix.conjTranspose hs
  rw [conjTranspose_mul,(hy j).isHermitian.eq] at hs'
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← conjTranspose_mul,← hs',Matrix.mul_assoc,← hs]

theorem receiver [Nonempty Ω] {Y : Ω → Mat n} {L : Matrix k n ℂ}
    (hy : ∀ j, (Y j).PosSemidef) (hl : Lᴴ*L = ∑ j, Y j) :
    ∃ E : Ω → Mat k, (∀ j, (E j).PosSemidef) ∧ (∑ j, E j) = 1 ∧
      ∀ j, Lᴴ*E j*L = Y j := by
  classical
  obtain ⟨R,hr,ha⟩ := range_inverse L
  have hz : (1-L*R)*L = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,hr,sub_self]
  have hp := posSemidef_conjTranspose_mul_self (1-L*R)
  rw [conjTranspose_sub,conjTranspose_one,ha.eq,Matrix.mul_sub,Matrix.mul_one,
    ← Matrix.mul_assoc,hz,Matrix.zero_mul,sub_zero] at hp
  let k₀ := Classical.arbitrary Ω
  refine ⟨fun j => Rᴴ * Y j * R + if j = k₀ then 1-L*R else 0,?_,?_,?_⟩
  · intro j
    apply ((hy j).conjTranspose_mul_mul_same R).add
    split
    · exact hp
    · exact PosSemidef.zero
  · rw [Finset.sum_add_distrib,← Matrix.sum_mul,← Matrix.mul_sum,← hl,
      ← Matrix.mul_assoc,← conjTranspose_mul,ha.eq,hr]
    simp
  · intro j
    rw [Matrix.mul_add,Matrix.add_mul,split_range hy hl hr,Matrix.mul_assoc]
    split <;> simp [hz]

open QuantumLearning.CombFactor

variable {P : List Port}

theorem causal_receiver [Nonempty Ω] {G : Ω → Sq P ℂ} (ha : inputDim P ≠ 0)
    (ho : outputDim P ≠ 0) (hg : ∀ j, (G j).PosSemidef)
    (hf : tester (portSpace P) (∑ j, G j)) :
    ∃ (T : Tester P (history P)) (E : Ω → Sq P ℂ),
      (∀ j, (E j).PosSemidef) ∧ (∑ j, E j) = 1 ∧
      ∀ j c z, observed T (E j) c z = rp (G j) (c.scaled z) := by
  obtain ⟨T,ht⟩ := portTester_realized ha ho hf
  let Y := fun j => (outputDim P : ℂ) • G j
  have hs : ∑ j, Y j = (outputDim P : ℂ) • ∑ j, G j := by rw [Finset.smul_sum]
  have hy : ∀ j, (Y j).PosSemidef := fun j => (hg j).smul (by positivity)
  obtain ⟨E,he,h1,hw⟩ := receiver (L := T.wires) hy (ht.trans hs.symm)
  exact ⟨T,E,he,h1,fun j => observed_eq (hw j)⟩

end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.receiver
#print axioms QuantumLearning.Reset.causal_receiver
