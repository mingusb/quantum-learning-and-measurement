import ReceiverDecisionCutoffVerify

/-!
# Uniform error needed to absorb the signal in the foreground model
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift.Cutoff

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


def fitForeground : FitData := ⟨foreground,⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨-19460402262842958239510264739936411021308617154772492826224747,-105127716837268341891144021859633778079185513002403266484950000⟩⟩,783097126843848095472996303600295290361938201196863284386308524747,213061169729779872594982984662618477035549795930115167265581187032689569727548941638301972408⟩

def idsForeground : List (ℕ × ℕ) := [(0,5308028513768460779520),(144,2088293108850245089166),(145,2603678377384160267772)]

theorem boundForeground : Thresholds foreground 100623811269651780983 100623811269651780984 := by
  exact verified fitForeground idsForeground (by decide +kernel)

end QuantumLearning.Receiver.Decision.Drift.Cutoff

#print axioms QuantumLearning.Receiver.Decision.Drift.Cutoff.boundForeground

