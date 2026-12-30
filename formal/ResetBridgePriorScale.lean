import ResetBridgePriorSeparation
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}
variable {p : Mat d → Ω → ℝ} {L : ℝ} {x : κ → ℝ} {e : Experiment κ Ω}

open Real

def gain : ℝ := 1048576
def width (n : ℕ) (ε : ℝ) := gain * ε / √n

theorem gain_pos : 0 < gain := by norm_num [gain]

theorem width_pos {n : ℕ} (hn : 0 < n) (he : 0 < ε) : 0 < width n ε := by
  unfold width gain
  positivity

theorem width_sq (n : ℕ) (ε : ℝ) : width n ε ^ 2 = gain^2 * ε^2 / n := by
  rw [width,div_pow,sq_sqrt (by positivity),mul_pow]

theorem radius_width {n : ℕ} (hn : 0 < n) (ε : ℝ) :
    radius n (width n ε) = 12 * gain * ε := by
  rw [radius_eq,width]
  field_simp

theorem width_admissible {n : ℕ} (hn : 0 < n) (he' : 48 * gain * ε ≤ 1) :
    2 * radius n (width n ε) ≤ 1/2 := by
  rw [radius_width hn]
  linarith

omit [DecidableEq D] in
theorem dimension (q : Coordinates d κ) (hd : Fintype.card D ≤ 3 * Fintype.card d) :
    (Fintype.card D : ℝ)^2 ≤ 9 * Fintype.card κ := by
  rw [Lower.card_real q]
  have ht : (Fintype.card D : ℝ) ≤ 3 * Fintype.card d := by exact_mod_cast hd
  nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2]

theorem success_scale {n r : ℕ} (hn : 0 < n) (hr : (n : ℝ)^2 ≤ 9 * r) (ε : ℝ) :
    4 * radius n (width n ε) * (12 * n * ε) ≤
      5184/gain * r * width n ε ^ 2 := by
  rw [radius_width hn,width_sq]
  have hg := gain_pos
  field_simp
  nlinarith only [hr]

theorem success_small {n r : ℕ} (hn : 0 < n) (hr : (n : ℝ)^2 ≤ 9 * r) (ε : ℝ) :
    4 * radius n (width n ε) * (12 * n * ε) ≤ r * width n ε ^ 2 / 128 := by
  refine (success_scale hn hr ε).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right (show 5184/gain ≤ 1/128 by norm_num [gain])
    (show 0 ≤ r * width n ε ^ 2 by positivity)).trans_eq (by ring)

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.width_sq
#print axioms QuantumLearning.Reset.CosinePrior.width_admissible
#print axioms QuantumLearning.Reset.CosinePrior.dimension
#print axioms QuantumLearning.Reset.CosinePrior.success_scale
#print axioms QuantumLearning.Reset.CosinePrior.success_small
