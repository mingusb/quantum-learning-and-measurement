import ReceiverDecisionCutoffVerify

/-!
# Uniform error needed to absorb the signal in the offset model
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift.Cutoff

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


def fitOffset : FitData := ⟨offset,⟨⟨-267202151191556458571000000,41091752373905823321000000⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩,1,3071418123985085517813200⟩

def idsOffset : List (ℕ × ℕ) := [(0,5000000000000000000000),(400,5000000000000000000000)]

theorem boundOffset : Thresholds offset 1135928586452451496 1135928586452451497 := by
  exact verified fitOffset idsOffset (by decide +kernel)

end QuantumLearning.Receiver.Decision.Drift.Cutoff

#print axioms QuantumLearning.Receiver.Decision.Drift.Cutoff.boundOffset

