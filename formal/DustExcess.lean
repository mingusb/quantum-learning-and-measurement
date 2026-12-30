import DustRadius

/-!
# From the radial length to the area in a direction
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
open scoped Real

theorem reciprocal_error {x y : ℝ} (hx : 1/4 ≤ x)
    (hl : |x - 1 + y| ≤ 2/10^63) (hu : |x - 1| ≤ 5/10^34) :
    |x⁻¹ - 1 - y| ≤ 3/10^63 := by
  have hp : 0 < x := by linarith
  have he : x⁻¹ - 1 - y = (x-1)^2/x - (x-1+y) := by field_simp; ring
  rw [he]
  apply (abs_sub _ _).trans
  have hu' := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hu'
  have hr : |(x-1)^2/x| ≤ 1/10^63 := by
    rw [abs_of_nonneg (by positivity),div_le_iff₀ hp]
    linarith only [hu',hx]
  linarith only [hr,hl]

def linearExcess (θ : ℝ) := max (2*magnitude*Real.cos (2*θ)) 0

theorem excess_error (θ : ℝ) : |radialExcess axis θ - linearExcess θ| ≤ 3/10^63 := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  apply reciprocal_error _ (radial_miss θ).1 (radial_miss θ).2
  have h := pow_le_pow_left₀ (by norm_num) (along_lower axis θ) 2
  norm_num at h
  exact h

theorem along_cont (a : Circle) : Continuous (along a) := by
  have hc := transport.continuous_of_finiteDimensional
  unfold along ray
  fun_prop

theorem excess_cont (a : Circle) : Continuous (radialExcess a) := by
  exact (((((along_cont a).pow 2).inv₀ (fun θ => pow_ne_zero _ (along_pos a θ).ne')).sub
    continuous_const).max continuous_const)

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.reciprocal_error
#print axioms QuantumLearning.Receiver.Grain.excess_error
#print axioms QuantumLearning.Receiver.Grain.along_cont
#print axioms QuantumLearning.Receiver.Grain.excess_cont

