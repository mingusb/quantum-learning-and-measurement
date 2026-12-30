import ReceiverMinimum
import ReceiverStoreWest
import ReceiverStoreEast
import ReceiverStoreSouth
import ReceiverStoreNorth
import ReceiverGuardWest
import ReceiverGuardEast
import ReceiverGuardSouth
import ReceiverGuardNorth

/-!
# Rigorous minimizer enclosures for both memory models
-/

noncomputable section
namespace QuantumLearning.Receiver

def storeWalls : Face → Plane
  | .west => storeWest
  | .east => storeEast
  | .south => storeSouth
  | .north => storeNorth

theorem store_outside (w : Fit)
    (hw : ¬Inside storeFit.center storedRadius w) :
    (storeCeiling:ℝ) < planValue w selected := by
  refine four_faces (P := storeWalls) (Q := fun v => planValue v selected) ?_ ?_ w hw
  · intro b
    cases b
    · exact storeWest_high
    · exact storeEast_high
    · exact storeSouth_high
    · exact storeNorth_high
  · intro b
    cases b
    · exact stored_under storeWest_feasible
    · exact stored_under storeEast_feasible
    · exact stored_under storeSouth_feasible
    · exact stored_under storeNorth_feasible

def guardWalls : Face → Plane
  | .west => guardWest
  | .east => guardEast
  | .south => guardSouth
  | .north => guardNorth

theorem guard_outside (w : Fit)
    (hw : ¬Inside protectedFit.center protectedRadius w) :
    (protectedCeiling:ℝ) < fullPrice w := by
  refine four_faces (P := guardWalls) (Q := fullPrice) ?_ ?_ w hw
  · intro b
    cases b
    · exact guardWest_high
    · exact guardEast_high
    · exact guardSouth_high
    · exact guardNorth_high
  · intro b
    cases b
    · exact shielded_under guardWest_feasible
    · exact shielded_under guardEast_feasible
    · exact shielded_under guardSouth_feasible
    · exact shielded_under guardNorth_feasible

theorem stored_minimizer :
    ∃ w, Inside storeFit.center storedRadius w ∧
      ∀ v, planValue w selected ≤ planValue v selected :=
  captured_min (continuous_price selected) stored_radius_pos.le value_at_store store_outside

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.store_outside
#print axioms QuantumLearning.Receiver.guard_outside
#print axioms QuantumLearning.Receiver.stored_minimizer

