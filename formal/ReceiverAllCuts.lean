import ReceiverPart00
import ReceiverPart01
import ReceiverPart02
import ReceiverPart03
import ReceiverPart04
import ReceiverPart05
import ReceiverPart06
import ReceiverPart07
import ReceiverPart08
import ReceiverPart09
import ReceiverPart10
import ReceiverPart11
import ReceiverPart12
import ReceiverPart13
import ReceiverPart14
import ReceiverPart15
import ReceiverPart16
import ReceiverPart17
import ReceiverPart18
import ReceiverPart19

/-!
# All 199 possible interior readout times
-/

noncomputable section
namespace QuantumLearning.Receiver

set_option maxRecDepth 9000
set_option maxHeartbeats 6000000

theorem all_boundaries (k : ℕ) (hl : 1 ≤ k) (hu : k < 200) :
    EndBounds distances allowance cutCeiling k := by
  by_cases h : k < 11
  · exact interval00 k (by omega) h
  have lower0 : 11 ≤ k := by omega
  clear h
  by_cases h : k < 21
  · exact interval01 k (by omega) h
  have lower1 : 21 ≤ k := by omega
  clear h
  by_cases h : k < 31
  · exact interval02 k (by omega) h
  have lower2 : 31 ≤ k := by omega
  clear h
  by_cases h : k < 41
  · exact interval03 k (by omega) h
  have lower3 : 41 ≤ k := by omega
  clear h
  by_cases h : k < 51
  · exact interval04 k (by omega) h
  have lower4 : 51 ≤ k := by omega
  clear h
  by_cases h : k < 61
  · exact interval05 k (by omega) h
  have lower5 : 61 ≤ k := by omega
  clear h
  by_cases h : k < 71
  · exact interval06 k (by omega) h
  have lower6 : 71 ≤ k := by omega
  clear h
  by_cases h : k < 81
  · exact interval07 k (by omega) h
  have lower7 : 81 ≤ k := by omega
  clear h
  by_cases h : k < 91
  · exact interval08 k (by omega) h
  have lower8 : 91 ≤ k := by omega
  clear h
  by_cases h : k < 101
  · exact interval09 k (by omega) h
  have lower9 : 101 ≤ k := by omega
  clear h
  by_cases h : k < 111
  · exact interval10 k (by omega) h
  have lower10 : 111 ≤ k := by omega
  clear h
  by_cases h : k < 121
  · exact interval11 k (by omega) h
  have lower11 : 121 ≤ k := by omega
  clear h
  by_cases h : k < 131
  · exact interval12 k (by omega) h
  have lower12 : 131 ≤ k := by omega
  clear h
  by_cases h : k < 141
  · exact interval13 k (by omega) h
  have lower13 : 141 ≤ k := by omega
  clear h
  by_cases h : k < 151
  · exact interval14 k (by omega) h
  have lower14 : 151 ≤ k := by omega
  clear h
  by_cases h : k < 161
  · exact interval15 k (by omega) h
  have lower15 : 161 ≤ k := by omega
  clear h
  by_cases h : k < 171
  · exact interval16 k (by omega) h
  have lower16 : 171 ≤ k := by omega
  clear h
  by_cases h : k < 181
  · exact interval17 k (by omega) h
  have lower17 : 181 ≤ k := by omega
  clear h
  by_cases h : k < 191
  · exact interval18 k (by omega) h
  have lower18 : 191 ≤ k := by omega
  clear h
  exact interval19 k (by omega) hu

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.all_boundaries
