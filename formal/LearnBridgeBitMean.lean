import LearnBridgeBitTree

/-!
# Equality of the operational mean and the operator series
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x : ℝ} {m n k : ℕ}

theorem report_mul_real (imag : Bool) (z : ℂ) (r : ℝ) :
    report imag (z * r) = report imag z * r := by
  rw [mul_comm z, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]

theorem report_quarter (imag : Bool) (z : ℂ) (F : Out → ℂ) :
    report imag (z * (4:ℂ)⁻¹ * ∑ o, F o) = (∑ o, report imag (z * F o)) / 4 := by
  rw [mul_right_comm, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, report_mul_real,
    mul_sum, map_sum, div_eq_mul_inv]

theorem bit_mean (imag : Bool) (ps : List (Pulse E R)) (e : E) (z : ℂ) (hx : |x| ≤ 1) :
    2 * bitMass imag x ps z e - ‖e‖^2 =
      report imag (z * expect e (value (cascade ps) x 1)) := by
  induction ps generalizing e z with
  | nil =>
    rw [bitMass, coin, cascade, value_constant]
    change _ = report imag (z * expect e 1)
    rw [expect_one, report_mul_real]
    ring
  | cons p ps ih =>
    rw [bitMass, cascade, value_convolve (selected_controlled p.side p.control)
      (cascade_controlled ps) hx]
    change _ = report imag (z * expect e
      (value (selected p.side p.u) x (value (cascade ps) x 1)))
    rw [expect_selected _ p.control hx, ← mul_assoc, report_quarter]
    simp_rw [← mul_assoc, ← ih]
    rw [sum_sub_distrib, ← mul_sum, branch_mass p.isometry hx]
    ring

theorem probability_series (ps : List (Pulse E R)) {e : E} (he : ‖e‖ = 1)
    (imag : Bool) (hx : |x| ≤ 1) :
    report imag (∑' j, coeff ps e j * (x : ℂ)^j) = 2 * probability ps e imag x - 1 := by
  rw [coeff_tsum _ _ hx, probability, ← one_mul (expect _ _), ← bit_mean _ _ _ _ hx, he, one_pow]

#print axioms bit_mean
#print axioms probability_series

end QuantumLearning.Control.Probe
