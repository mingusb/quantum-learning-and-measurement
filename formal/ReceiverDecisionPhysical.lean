import ReceiverDecisionSI

/-!
# Phase bounds for the tabulated Earth contribution
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


def earth := input template unitAction
def offsetSpace := constants template unitAction

theorem earth_free :
    509725868464310834/10^49 < ‖earth‖ ∧ ‖earth‖ < 509725868464310836/10^49 := by
  rw [earth,signal_norm unit_pos.le]
  constructor
  · have h := mul_le_mul_of_nonneg_left scale_bounds.1 unit_pos.le
    unfold lowScale at h
    push_cast at h
    linarith only [h,unit_bounds.1]
  · have h := mul_le_mul_of_nonneg_left scale_bounds.2 unit_pos.le
    unfold highScale at h
    push_cast at h
    linarith only [h,unit_bounds.2]

theorem earth_fitted :
    28949608624/10^44 < Metric.infDist earth (offsetSpace : Set _) ∧
    Metric.infDist earth (offsetSpace : Set _) < 28949608661/10^44 := by
  obtain ⟨a,b⟩ := unknown unit_pos.le
  unfold lowScale units16 at a
  unfold fitUpper at b
  push_cast at a b
  change _ < action unitAction ∧ action unitAction < _
  exact ⟨by linarith only [a,unit_bounds.1],by linarith only [b,unit_bounds.2]⟩

theorem earth_angles : separation earth ⊥ = ‖earth‖ ∧
    separation earth offsetSpace = Metric.infDist earth (offsetSpace : Set _) := by
  constructor
  · rw [separation,Submodule.bot_coe,Metric.infDist_singleton,dist_zero_right,clip]
    exact min_eq_left (by linarith only [earth_free.2,Real.pi_gt_d2])
  · rw [separation,clip]
    exact min_eq_left (by linarith only [earth_fitted.2,Real.pi_gt_d2])

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.earth_free
#print axioms QuantumLearning.Receiver.Decision.earth_fitted
#print axioms QuantumLearning.Receiver.Decision.earth_angles

