import DustArea

/-!
# Two measurable regions of strictly opposite distance change
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

def margin : ℝ := 95/10^36
def midway : ℝ := 9505/10^38
def gap : ℝ := 949/10^37

theorem add_mag (z w : ℂ) : ‖z+w‖^2 = ‖z‖^2 + ‖w‖^2 + 2*(w*conj z).re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem squared_response (z : ℂ) : ‖leading z‖^2 =
    (1+‖shear earth finish‖^2)*‖z‖^2 + 2*(alignment z).re := by
  have hp : pull (shear earth finish) z * conj z = alignment z := by
    unfold pull alignment
    ring
  rw [leading,add_mag,hp,pull_norm,mul_pow]
  ring

theorem inward_prediction {z : ℂ} (hz : z ∈ inward) : ‖leading z‖ ≤ (1-midway)*‖z‖ := by
  change (alignment z).re ≤ -threshold z at hz
  unfold threshold at hz
  have hc : 1+‖shear earth finish‖^2 - 2*cut ≤ (1-midway)^2 := by
    rw [earth_shear_squared]
    norm_num [tick,numerator,cut,midway]
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num [midway]) (norm_nonneg _))
  rw [squared_response,mul_pow]
  linarith only [hz,mul_le_mul_of_nonneg_right hc (sq_nonneg ‖z‖)]

theorem outward_prediction {z : ℂ} (hz : tilt (tilt z) ∈ inward) :
    (1+midway)*‖z‖ ≤ ‖leading z‖ := by
  change (alignment (tilt (tilt z))).re ≤ -threshold (tilt (tilt z)) at hz
  rw [tilt_re,tilt_im,threshold,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map] at hz
  have hc : (1+midway)^2 ≤ 1+‖shear earth finish‖^2 + 2*cut := by
    rw [earth_shear_squared]
    norm_num [tick,numerator,cut,midway]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [squared_response,mul_pow]
  linarith only [hz,mul_le_mul_of_nonneg_right hc (sq_nonneg ‖z‖)]

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.add_mag
#print axioms QuantumLearning.Receiver.Grain.squared_response
#print axioms QuantumLearning.Receiver.Grain.inward_prediction
#print axioms QuantumLearning.Receiver.Grain.outward_prediction

