import ReceiverDecisionCircleSine

/-!
# Bounds on the two polarizations in the fixed sky direction
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

open QuantumLearning.Receiver.Grain

theorem twice_sine (t : ℝ) : Real.cos t = 1-2*Real.sin (t/2)^2 := by
  have h := Real.cos_two_mul' (t/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  linarith only [h,Real.sin_sq_add_cos_sq (t/2)]

theorem declination_cos : 8745515/10^7 ≤ Real.cos south ∧
    Real.cos south ≤ 8745724/10^7 := by
  obtain ⟨a,b⟩ := southHalf_range
  rw [twice_sine]
  exact ⟨by linarith only [pow_le_pow_left₀ (le_trans (by norm_num) a) b 2],
    by linarith only [pow_le_pow_left₀ (by norm_num) a 2]⟩

theorem node_loss : 19548993/10^10 ≤ 1-Real.cos offset ∧
    1-Real.cos offset ≤ 1954900/10^9 := by
  obtain ⟨a,b⟩ := nodeHalf_range
  rw [twice_sine]
  exact ⟨by linarith only [pow_le_pow_left₀ (by norm_num) a 2],
    by linarith only [pow_le_pow_left₀ (le_trans (by norm_num) a) b 2]⟩

theorem negative_aspect :
    977162/10^7 ≤ -aspect ∧ -aspect ≤ 977169/10^7 := by
  have he : -aspect = Real.sin (south-obliquity) +
      Real.cos south * Real.sin obliquity * (1-Real.cos offset) := by
    rw [aspect,Real.sin_sub,ascension_identity,Real.sin_neg,Real.cos_neg]
    ring
  obtain ⟨s,t⟩ := inclination_range
  obtain ⟨a,b⟩ := declination_cos
  obtain ⟨c,d⟩ := tilt_range
  obtain ⟨e,f⟩ := node_loss
  have hb := le_trans (by norm_num : (0:ℝ) ≤ 8745515/10^7) a
  have hc := le_trans (by norm_num : (0:ℝ) ≤ 3975674719/10^10) c
  have hd := le_trans (by norm_num : (0:ℝ) ≤ 19548993/10^10) e
  have hl := mul_le_mul (mul_le_mul a c (by norm_num) hb) e (by norm_num) (mul_nonneg hb hc)
  have hu := mul_le_mul (mul_le_mul b d hc (by norm_num)) f hd (by norm_num)
  rw [he]
  exact ⟨by linarith only [s,hl],by linarith only [t,hu]⟩

def major : ℝ := 1+aspect^2
def minor : ℝ := -(2*aspect)

theorem axis_limits :
    10095484/10^7 ≤ major ∧ major ≤ 10095487/10^7 ∧
    1954324/10^7 ≤ minor ∧ minor ≤ 1954338/10^7 := by
  obtain ⟨h,g⟩ := negative_aspect
  have h1 := pow_le_pow_left₀ (by norm_num) h 2
  have h2 := pow_le_pow_left₀ (le_trans (by norm_num) h) g 2
  unfold major minor
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.twice_sine
#print axioms QuantumLearning.Receiver.Decision.declination_cos
#print axioms QuantumLearning.Receiver.Decision.node_loss
#print axioms QuantumLearning.Receiver.Decision.negative_aspect
#print axioms QuantumLearning.Receiver.Decision.axis_limits

