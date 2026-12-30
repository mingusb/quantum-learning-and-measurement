import ReceiverData

/-!
# Interval inequalities for all 20,100 possible blocks
-/

noncomputable section
namespace QuantumLearning.Receiver

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem every_interval : valid location origin table = true := by decide +kernel

theorem endpoint : (last origin table).cost = upper := by decide +kernel

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.every_interval
#print axioms QuantumLearning.Receiver.endpoint

