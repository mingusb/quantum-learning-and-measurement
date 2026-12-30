import StopBridgeRandomVector
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset InnerProductSpace
namespace Average
open Local

variable {X Y : Type} [MeasurableSpace X] [Fintype Y]
    {μ : Measure X} {A : Y → ℂ} {B : X → Y → ℂ → ℂ} {K α : ℝ}

namespace Assumptions
variable (h : Assumptions μ A B K)
include h

omit h [MeasurableSpace X] in
theorem energy_eq (A : Y → ℂ) (B : X → Y → ℂ → ℂ) (x : X) (z : ℂ) :
    energy A B x z = ENNReal.ofReal (1/‖z-1‖^2) * ENNReal.ofReal (distance A B x z) := by
  rw [energy,← ENNReal.ofReal_mul (by positivity),distance,one_div,inv_mul_eq_div,
    Finset.sum_div,ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  rfl

theorem distance_eq (x : X) (z : ℂ) :
    ENNReal.ofReal (distance A B x z) = ENNReal.ofReal (‖z-1‖^2) * energy A B x z := by
  by_cases hz : z = 1
  · simp [hz,distance,h.anchor]
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  rw [energy_eq,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    mul_div_cancel₀ _ (by positivity),ENNReal.ofReal_one,one_mul]

theorem boundary_bound (hz : ‖z‖ = 1) :
    ∫⁻ x, energy A B x z ∂μ ≤ ENNReal.ofReal K := by
  simp only [energy_eq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl (h.bound z hz)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  by_cases he : z = 1
  · simpa only [he,sub_self,norm_zero,zero_pow (by norm_num : 2 ≠ 0),mul_zero] using h.nonneg
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  field_simp
  exact le_rfl

theorem pointwise_bound (hw : w ∈ ball (0:ℂ) 1) (x : X) :
    energy A B x w ≤ mean w (energy A B x) := by
  have hh (y : Y) : inside (B x y) := fun z _ => (h.analytic x y).analyticAt z
  have he := sum_le_sum (s:=univ) fun y _ => slope_mean (hh y) (h.anchor x y) hw
  refine he.trans_eq ?_
  simp only [mean,energy,Finset.mul_sum]
  exact (lintegral_finsetSum univ fun y _ =>
    (kernel_continuous hw).measurable.ennreal_ofReal.mul
      (h.quotient_measurable (x:=fun _ => x) measurable_const circle_continuous.measurable y)).symm

#print axioms energy_eq
#print axioms boundary_bound
#print axioms pointwise_bound
end Assumptions
end Average
end Phase.Certification.Integrated
