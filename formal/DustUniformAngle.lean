import DustUniformExcess

/-!
# First-order contact probability and the quadratic remainder
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


variable (p : Run)

open scoped Real

theorem linear_integral : (∫ θ in -π..π, p.linearExcess θ) = 4*p.magnitude := by
  have h : p.linearExcess = fun θ => (2*p.magnitude)*halfCos (2*θ) := by
    funext θ
    rw [linearExcess,halfCos,mul_max_of_nonneg _ _ (mul_nonneg (by norm_num) p.mag_bound.1),mul_zero]
  rw [h,intervalIntegral.integral_const_mul,double_cosine]
  ring

theorem excess_integrated :
    |(∫ θ in -π..π, p.radialExcess p.axis θ) - 4*p.magnitude| ≤ 14*p.ξ^2 * (2*π) := by
  have hc : Continuous p.linearExcess := by unfold linearExcess; fun_prop
  have hl : -π ≤ π := by linarith [Real.pi_pos]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -π) (b := π) (f := fun θ => p.radialExcess p.axis θ - p.linearExcess θ)
    (C := 14*p.ξ^2) (fun θ _ => by rw [Real.norm_eq_abs]; exact p.excess_error θ)
  rw [intervalIntegral.integral_sub ((p.excess_cont p.axis).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),linear_integral,Real.norm_eq_abs,abs_of_nonneg
      (sub_nonneg.mpr hl)] at he
  linarith only [he]

theorem radial_probability {r : ℝ} (hr : 0 < r) :
    p.newly r = (∫ θ in -π..π, p.radialExcess p.axis θ)/(8*π) := by
  rw [newly,fraction,p.area_radial p.axis hr,impact,disk_area (by positivity),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
    integral_Ioc_eq_integral_Ioo]
  have hp := Real.pi_pos
  field_simp
  ring

theorem angular_bound {r : ℝ} (hr : 0 < r) :
    |p.newly r - p.magnitude/(2*π)| ≤ 7/2*p.ξ^2 := by
  rw [p.radial_probability hr]
  have he (x : ℝ) : x/(8*π)-p.magnitude/(2*π) = (x-4*p.magnitude)/(8*π) := by
    have hp := Real.pi_pos
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (show 0 < 8*π by positivity),div_le_iff₀ (by positivity)]
  linarith only [p.excess_integrated]
end Run

end QuantumLearning.Receiver.Grain.Uniform

#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.linear_integral
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.excess_integrated
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.radial_probability
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.angular_bound

