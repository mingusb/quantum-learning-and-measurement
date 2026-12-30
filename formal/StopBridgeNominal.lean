import StopBridgeTransformation
import EchoMemoryBound

open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}

open Phase.EchoMemory

variable {ω : Type} [Fintype ω] {B : ω → Matrix b a ℂ} {P : Matrix b a ℂ}

omit [Fintype b] [DecidableEq b] in
theorem pure_output (ho : ∀ X : Mat a, ∑ x, B x * X * (B x)ᴴ = P * X * Pᴴ) :
    output B = outer P P := by
  ext ⟨i,u⟩ ⟨j,v⟩
  have he := Matrix.ext_iff.mpr (ho (Matrix.single u v 1)) i j
  simpa [output,outer_apply,Matrix.sum_apply,Matrix.mul_apply,Matrix.single_apply,ite_and]
    using he

omit [DecidableEq b] in
/-- An isometric output forces every surviving path through any cut to retain
at least the dimension of the arbitrary external input. -/
theorem nominal_cut [Nonempty a] (hi : Pᴴ*P = 1) (ho : output B = outer P P) :
    (∃ h, B h ≠ 0) ∧
    ∀ h, B h ≠ 0 → ∀ (d : Type) [Fintype d] (C : Matrix b d ℂ) (L : Matrix d a ℂ),
      C * L = B h → Fintype.card a ≤ Fintype.card d := by
  have hp : hs P P ≠ 0 := by
    rw [hs,hi,Matrix.trace_one]
    exact Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
  obtain ⟨c,hc,hb⟩ := pure_branches ho hp
  constructor
  · obtain ⟨x,hx⟩ := nonzero_branch hc
    refine ⟨x,?_⟩
    rw [hb]
    exact smul_ne_zero hx (fun he => hp (by simp [hs,he]))
  intro x hx d _ C L he
  have hn : c x ≠ 0 := fun h => hx (by rw [hb,h,zero_smul])
  have ht : ((c x)⁻¹ • (Pᴴ*C)) * L = 1 := by
    rw [Matrix.smul_mul,Matrix.mul_assoc,he,hb,Matrix.mul_smul,hi,smul_smul,
      inv_mul_cancel₀ hn,one_smul]
  rw [← Matrix.rank_one (R:=ℂ) (n:=a),← ht]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height _)

omit [DecidableEq b] in
theorem nominal_register [Nonempty a] {budget : ℕ} {K : Paths n a b ω m}
    (hk : Runs n b budget K) (j : Fin m) (hj : j.val+1 < m)
    (hi : Pᴴ*P = 1) (ho : output (K (fun _ => 1)) = outer P P) :
    Fintype.card a ≤ budget := by
  obtain ⟨⟨x,hx⟩,hc⟩ := nominal_cut hi ho
  obtain ⟨d,_,hd,C,L,_,he,_⟩ := hk.cut (fun _ : Unit => 1) j hj x
  exact (hc x hx d C L he).trans hd

theorem identity_register [Nonempty a] {budget : ℕ} {K : Paths n a a ω m}
    (hk : Runs n a budget K) (j : Fin m) (hj : j.val+1 < m)
    (ho : ∀ X : Mat a, ∑ x, K (fun _ => 1) x * X * (K (fun _ => 1) x)ᴴ = X) :
    Fintype.card a ≤ budget :=
  nominal_register hk j hj (P:=1) (by simp) (pure_output (by simpa using ho))

#print axioms unitary_iff
#print axioms nominal_cut
#print axioms identity_register
end Phase.Operations
