import ReceiverDecisionDriftEarth

/-!
# The probability of a correct decision after fitting eight real parameters
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


theorem full_excess :
    188843157/10^47 < odds finput full - 1/2 ∧
    odds finput full - 1/2 < 188843164/10^47 := by
  obtain ⟨a,b⟩ := full_phase
  have hu := lt_trans b (by norm_num : (377686327:ℝ)/10^47 < 1/10^30)
  obtain ⟨x,y⟩ := near_linear Metric.infDist_nonneg hu.le
  have h := lt_trans b (by linarith only [Real.pi_gt_d2] : (377686327:ℝ)/10^47 < π/2)
  rw [odds,separation,clip,min_eq_left h.le]
  exact ⟨by linarith only [a,x],by linarith only [b,y]⟩

theorem full_sign :
    71323475/10^85 < signOdds finput full - 1/2 ∧
      signOdds finput full - 1/2 < 71323482/10^85 := by
  rw [quadratic_excess]
  obtain ⟨a,b⟩ := full_excess
  have h := lt_trans (by norm_num : (0:ℝ) < 188843157/10^47) a
  exact ⟨by linarith only [pow_lt_pow_left₀ a (by norm_num) (by decide : (2:ℕ) ≠ 0)],
    by linarith only [pow_lt_pow_left₀ b h.le (by decide : (2:ℕ) ≠ 0)]⟩

theorem full_threshold :
    41589970*10^31 < threshold finput full ∧ threshold finput full < 41589972*10^31 := by
  obtain ⟨a,b⟩ := full_phase
  have h := lt_trans (by norm_num : (0:ℝ) < 377686316/10^47) a
  rw [threshold,lt_div_iff₀ h,div_lt_iff₀ h]
  exact ⟨by linarith only [b,Real.pi_gt_d20],by linarith only [a,Real.pi_lt_d20]⟩

end QuantumLearning.Receiver.Decision.Drift

#print axioms QuantumLearning.Receiver.Decision.Drift.full_excess
#print axioms QuantumLearning.Receiver.Decision.Drift.full_sign
#print axioms QuantumLearning.Receiver.Decision.Drift.full_threshold

