import ReceiverDecisionCutoffVerify

/-!
# Uniform error needed to absorb the signal in the known model
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift.Cutoff

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


def fitKnown : FitData := ⟨knownOnly,⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩,1,273080972802045248331172899⟩

def idsKnown : List (ℕ × ℕ) := [(0,1)]

theorem boundKnown : Thresholds knownOnly 100995849767146165469 100995849767146165470 := by
  exact verified fitKnown idsKnown (by decide +kernel)

end QuantumLearning.Receiver.Decision.Drift.Cutoff

#print axioms QuantumLearning.Receiver.Decision.Drift.Cutoff.boundKnown

