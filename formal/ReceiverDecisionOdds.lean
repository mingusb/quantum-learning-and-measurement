import ReceiverDecisionPhysical

/-!
# Guaranteed probability above a fair guess for one exposure
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


theorem near_linear {x : ℝ} (h : 0 ≤ x) (hu : x ≤ 1/10^30) :
    x/2 - 1/10^90 < (1+Real.sin x)/2 - 1/2 ∧
    (1+Real.sin x)/2 - 1/2 ≤ x/2 := by
  have hp := tangent h (by linarith only [hu,Real.pi_gt_d2])
  have hl := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=x)) h
  have hb := pow_le_pow_left₀ h hu 3
  exact ⟨by linarith only [hp,hl,hb], by linarith only [Real.sin_le h]⟩

theorem known_excess :
    25486293423215541/10^48 < odds earth ⊥ - 1/2 ∧
    odds earth ⊥ - 1/2 < 25486293423215542/10^48 := by
  unfold odds
  rw [earth_angles.1]
  obtain ⟨a,b⟩ := earth_free
  obtain ⟨x,y⟩ := near_linear (norm_nonneg earth) (by linarith only [b])
  exact ⟨by linarith only [a,x],by linarith only [b,y]⟩

theorem fitted_excess :
    14474804311/10^44 < odds earth offsetSpace - 1/2 ∧
    odds earth offsetSpace - 1/2 < 14474804331/10^44 := by
  unfold odds
  rw [earth_angles.2]
  obtain ⟨a,b⟩ := earth_fitted
  obtain ⟨x,y⟩ := near_linear (show 0 ≤ Metric.infDist earth (offsetSpace : Set _)
    from Metric.infDist_nonneg) (by linarith only [b])
  exact ⟨by linarith only [a,x],by linarith only [b,y]⟩

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.near_linear
#print axioms QuantumLearning.Receiver.Decision.known_excess
#print axioms QuantumLearning.Receiver.Decision.fitted_excess

