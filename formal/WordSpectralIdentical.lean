import WordSpectralCopies

/-!
# The sharp overlap needs normalization only on repeated unitary assignments
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor QuantumLearning.GatePair Real

variable {m : ℕ} {n q d : Type} [Fintype n] [DecidableEq n] [Fintype q] [Fintype d]
  {U V : Mat n} {A : Matrix q (Slots m n) ℂ}

theorem OnUnits.compare (h : OnUnits A) (hu : Uᴴ * U = 1) (P : Pair U V) :
    cos (min (π/2) (m*P.b)) ≤ ‖⟪homogeneous A U,homogeneous A V⟫_ℂ‖ := by
  rcases Nat.eq_zero_or_pos m with h₀|hm
  · subst m
    have he : productKet 0 V = productKet 0 U := by funext s; simp [productKet]
    have hl : homogeneous A V = homogeneous A U := by rw [homogeneous,homogeneous,he]
    rw [hl,of_norm (h U hu),norm_one]
    exact Real.cos_le_one _
  rcases lt_or_ge ((m:ℝ)*P.b) (π/2) with hb|hb
  · have hl : P.b < π/2 :=
      lt_of_le_of_lt (le_mul_of_one_le_left P.pos (by exact_mod_cast hm)) hb
    obtain ⟨f,hs,he,hv,hx⟩ := P.traverse hu
    have hk := (homo_band (A:=A) hx).endpoint_bound hb.le
      (fun t => by rw [h (f t) (hv t),one_pow])
    rw [hs,he hl,homo_phase,inner_smul_right] at hk
    rw [min_eq_right hb.le]
    exact hk.trans ((Complex.re_le_norm _).trans_eq (by rw [norm_mul,norm_pow,P.norm_turn,one_pow,one_mul]))
  rw [min_eq_left hb,Real.cos_pi_div_two]
  exact norm_nonneg _

abbrev Batch (m : ℕ) (n : Type) := Fin m → n
abbrev Strategy (m : ℕ) (n : Type) [Fintype n] := Probe (fun _ : Fin m => n)

def emitted (B : Strategy m n) (U : Mat n) :=
  B.state (fun _ => U)

lemma emitted_unit (B : Strategy m n) (hu : Uᴴ * U = 1) : ‖emitted B U‖ = 1 :=
  B.state_unit (fun _ => hu)

theorem parallel_overlap [Nonempty n] (m : ℕ) (P : Pair U V) :
    ∃ B : Strategy m n, ‖⟪emitted B U,emitted B V⟫_ℂ‖ = cos (min (π/2) (m*P.b)) := by
  obtain ⟨B,hB⟩ := attain (n:=fun _ : Fin m => n) (U:=fun _ => U) (V:=fun _ => V) (fun _ => P)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hB
  exact ⟨B,hB⟩

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.OnUnits.compare
#print axioms QuantumLearning.WordSpectral.emitted_unit
#print axioms QuantumLearning.WordSpectral.parallel_overlap

