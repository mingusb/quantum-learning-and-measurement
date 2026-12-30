import ResetBridgePriorStrategy
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
open QuantumLearning.Block QuantumLearning.Block.Lower QuantumLearning.Block.Last
variable {B A T P κ Ω : Type}
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω]
  {ε γ N : ℝ} {n r : ℕ} {pre : Earlier T}

open Real
variable {p : Mat (Half B × P) → Ω → ℝ} {c : Ω → ℕ}
  {C : Criterion (B × P)} {Y : Ω → Mat (B × P)}

def factor (γ : ℝ) := 9 * gain^2 * copies γ

theorem factor_pos (hγ : 0 < γ) : 0 < factor γ := by
  have hg := gain_pos
  have hk := copies_pos hγ
  unfold factor
  positivity

omit [Nonempty B] [Nonempty P] [DecidableEq B] [DecidableEq P] in
theorem two_d (B P : Type) [Fintype B] [Fintype P] :
    (2:ℝ) * Fintype.card (Half B × P) ≤ Fintype.card (B × P) := by
  norm_cast
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem joint_required (hb : 2 ≤ Fintype.card B)
    {q : Coordinates (Half B × P) κ}
    (hp : Regular q p (2 * Fintype.card (Half B × P) * N)) (hn : 0 ≤ N)
    (he : 0 < ε) (he' : 48 * gain * ε ≤ 1) (hγ : 0 < γ)
    (hc : Confident C (split P (halves B)) p Y ε γ) :
    (Fintype.card (B × P) : ℝ)^2 < factor γ * N * ε^2 := by
  let : Nonempty (Half B) := half_nonempty hb
  have ht := operational (doubles P (halves B)) hp (by positivity)
    (Last.dimension P hb) he he' hγ hc
  have hp' := factor_pos hγ
  have hu := mul_le_mul_of_nonneg_left (two_d B P)
    (show 0 ≤ factor γ * N * ε^2 by positivity)
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (Fintype.card (B × P)) : (0:ℝ) ≤ _)
  unfold factor at *
  linarith only [ht,hu]

theorem scheme_expected (h : Scheme B P r p c) (hb : 2 ≤ Fintype.card B)
    (hn : 0 ≤ N) (hn' : ∀ H, Admissible H → ∑ y, p H y * (c y : ℝ) ≤ N)
    (he : 0 < ε) (he' : 48 * gain * ε ≤ 1) (hγ : 0 < γ)
    (hc : Confident C (split P (halves B)) p Y ε γ) :
    (Fintype.card (B × P) : ℝ)^2 < factor γ * N * ε^2 ∧
    (Fintype.card (B × P) : ℝ)^3 < 12 * factor γ * N * √r * ε^2 := by
  let : Nonempty (Half B) := half_nonempty hb
  refine ⟨joint_required hb (h.coherent (Coordinates.canonical _) hn') hn he he' hγ hc, ?_⟩
  have ht := operational (doubles P (halves B)) (h.expected (Coordinates.canonical _) hn')
    (by positivity) (Last.dimension P hb) he he' hγ hc
  exact ht.trans_eq (by unfold factor; ring)

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.joint_required
#print axioms QuantumLearning.Reset.CosinePrior.scheme_expected
