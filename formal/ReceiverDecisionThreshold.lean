import ReceiverDecisionGain

/-!
# Calibrated gain factors for two treatments of the constant tide
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


theorem ideal_threshold :
    3081649223586301 * 10^16 < threshold earth ⊥ ∧
    threshold earth ⊥ < 3081649223586302 * 10^16 := by
  obtain ⟨a,b⟩ := earth_free
  have hp : 0 < ‖earth‖ := lt_trans (by norm_num) a
  rw [threshold,Submodule.bot_coe,Metric.infDist_singleton,dist_zero_right,
    lt_div_iff₀ hp,div_lt_iff₀ hp]
  exact ⟨by linarith only [b,Real.pi_gt_d20],by linarith only [a,Real.pi_lt_d20]⟩

theorem fitted_threshold :
    5425967394 * 10^24 < threshold earth offsetSpace ∧
    threshold earth offsetSpace < 5425967402 * 10^24 := by
  obtain ⟨a,b⟩ := earth_fitted
  have hp : 0 < Metric.infDist earth (offsetSpace : Set _) := lt_trans (by norm_num) a
  rw [threshold,lt_div_iff₀ hp,div_lt_iff₀ hp]
  exact ⟨by linarith only [b,Real.pi_gt_d20],by linarith only [a,Real.pi_lt_d20]⟩

theorem calibrated_perfect {a : ℝ} (ha : 0 ≤ a) :
    (∃ (u : Slots template → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
      ∀ x ∈ offsetSpace, 1 ≤ average_success (tide_reading hu M) (a • earth) x) ↔
    threshold earth offsetSpace ≤ a := by
  rw [probability,gain_threshold (lt_trans (by norm_num) earth_fitted.1) ha]

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.ideal_threshold
#print axioms QuantumLearning.Receiver.Decision.fitted_threshold
#print axioms QuantumLearning.Receiver.Decision.calibrated_perfect

