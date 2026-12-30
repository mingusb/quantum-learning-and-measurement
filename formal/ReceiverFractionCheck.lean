import ReceiverCorrected
import ReceiverDual
import ReceiverScale

/-!
# Integer comparisons for the three protected precision endpoints
-/

noncomputable section
namespace QuantumLearning.Receiver

def units17 : ℕ := 100000000000000000
def left17 : ℕ := 197843810502303
def right17 : ℕ := 197843810502304
def cut17 : ℕ := 197450153181512

set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

theorem protected_left_check :
    (left17*highScale)^2*(controlScale^2*totalCost controlScale correctedEntries) ≤
      (correctedSignal^2*(scaledCost controlScale)^200)*units17^2 := by decide +kernel

theorem protected_right_check :
    protectedCeiling*units17^2 ≤ (right17*lowScale)^2 := by decide +kernel

theorem protected_cut_check :
    cutCeiling*units17^2 ≤ (cut17*lowScale)^2 := by decide +kernel

theorem protected_gap_check : cut17 < left17 := by decide +kernel

theorem units17_pos : 0 < units17 := by decide +kernel

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.protected_left_check
#print axioms QuantumLearning.Receiver.protected_right_check
#print axioms QuantumLearning.Receiver.protected_cut_check
#print axioms QuantumLearning.Receiver.protected_gap_check
#print axioms QuantumLearning.Receiver.units17_pos

