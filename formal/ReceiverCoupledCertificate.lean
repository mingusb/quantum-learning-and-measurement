import ReceiverCoupledProof

/-!
# The five enclosures for all 600 weighted samples
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

set_option maxHeartbeats 7000000

def rows : List Row := [
  ⟨46, 199668837, 199668842, 613921706⟩,
  ⟨38, 76303406, 76303409, 188215757⟩,
  ⟨33, 15479077, 15479081, 2829514⟩,
  ⟨37, 73858172, 73858175, 186701817⟩,
  ⟨46, 202666015, 202666020, 612790352⟩]

def groups : List (List Cell) :=
  [storeTable.take 46, (storeTable.drop 46).take 38, (storeTable.drop 84).take 33,
    (storeTable.drop 117).take 37, storeTable.drop 154]

theorem groups_valid : check rows groups = true := by decide +kernel

theorem groups_match : groups.map (List.map Cell.data) = selected := by
  apply same_groups
  · rw [selected_inputs,← List.map_flatten]
    decide +kernel
  · rw [selected_lengths]
    decide +kernel

theorem certified {w : Fit} (hw : Window storeFit.center storedRadius w) :
    List.Forall₂ (Envelope w) rows selected := by
  rw [← groups_match]
  exact all_rows hw groups_valid

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.groups_valid
#print axioms QuantumLearning.Receiver.Robust.groups_match
#print axioms QuantumLearning.Receiver.Robust.certified

