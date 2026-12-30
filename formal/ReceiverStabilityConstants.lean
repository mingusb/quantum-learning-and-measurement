import ReceiverStabilityBudget
import ReceiverStabilityCeiling

/-!
# The coefficients for the five chosen block lengths and the one-readout cost
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def errorRate : ℝ := 298463/10^6
def kept (δ : ℝ) := low - errorRate * δ
def tolerance : ℝ := 1/10000

theorem errorRate_pos : 0 < errorRate := by norm_num [errorRate]

theorem budget_five : budget [46,38,33,37,46] < (200*errorRate)^2 := by
  norm_num [budget,visibility,errorRate]

theorem tolerance_pos : 0 < tolerance := by norm_num [tolerance]

theorem residual_pos : 0 < kept tolerance := by norm_num [kept,low,tolerance,errorRate]

theorem nominal_comparison :
    433183/100000 * (penalty*oneRate tolerance)^2 < (kept tolerance)^2 := by
  norm_num [penalty,limit,oneRate,tolerance,visibility,high,kept,low,errorRate]

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.errorRate_pos
#print axioms QuantumLearning.Receiver.Robust.budget_five
#print axioms QuantumLearning.Receiver.Robust.tolerance_pos
#print axioms QuantumLearning.Receiver.Robust.residual_pos
#print axioms QuantumLearning.Receiver.Robust.nominal_comparison

