import DustFrame

/-!
# Uniform linearization error for the ellipse on the unit circle
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
open scoped Real

theorem mag_bound : 0 ≤ magnitude ∧ magnitude ≤ 2/10^34 :=
  ⟨norm_nonneg _,by unfold magnitude; linarith only [shear_magnitude.2]⟩

theorem close_radius (θ : ℝ) :
    |along axis θ ^ 2 - ‖leading (ray axis θ)‖^2| ≤ 1/10^63 := by
  obtain ⟨h,hx,hv⟩ := motion (ray axis θ)
  have hd := final_error h hx hv
  change |along axis θ - ‖leading (ray axis θ)‖| ≤ _ at hd
  rw [fraction_value,ray_unit,mul_one] at hd
  have hu : along axis θ ≤ 2 := endpoint_unit (ray_unit _ _)
  have hh : |along axis θ + ‖leading (ray axis θ)‖| ≤ 5 := by
    rw [abs_le]
    have ha := along_pos axis θ
    obtain ⟨l,_⟩ := abs_le.mp hd
    constructor <;> linarith [norm_nonneg (leading (ray axis θ))]
  rw [sq_sub_sq,abs_mul]
  exact (mul_le_mul hh hd (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem radial_miss (θ : ℝ) :
    |along axis θ ^ 2 - 1 + 2*magnitude*Real.cos (2*θ)| ≤ 2/10^63 ∧
    |along axis θ ^ 2 - 1| ≤ 5/10^34 := by
  have h := close_radius θ
  rw [radial_square] at h
  have hd := pow_le_pow_left₀ mag_bound.1 mag_bound.2 2
  have hc : |2*magnitude*Real.cos (2*θ)| ≤ 4/10^34 := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) mag_bound.1)]
    refine (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (mul_nonneg (by norm_num)
      mag_bound.1)).trans ?_
    linarith only [mag_bound.2]
  rw [abs_le] at h hc
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith only [hd,sq_nonneg magnitude,h.1,h.2,hc.1,hc.2]

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.mag_bound
#print axioms QuantumLearning.Receiver.Grain.close_radius
#print axioms QuantumLearning.Receiver.Grain.radial_miss

