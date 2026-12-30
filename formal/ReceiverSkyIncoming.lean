import ReceiverSkyFraction
import ReceiverSkyEvent

/-!
# Distribution of the record on pairs crossing the model horizon
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Tidal.Flow

theorem event_mass {b r : ℝ} (hb : smallKick b) (hr : 0 < r) (last p : ℝ) (i : Bool) :
    Grain.fraction r (events last p r b i) = arrivals last p r := by
  rw [events,crossing_record _ hb]
  cases i
  · exact opposite_counts last p hr
  rfl

theorem unique_mass {b r : ℝ} (hb : smallKick b) (hr : 0 < r) (last p : ℝ) (i : Bool) :
    Grain.fraction r (events last p r b i \ events last p r b (!i)) = exclusiveRate last p r := by
  rw [events,events,crossing_record _ hb,crossing_record _ hb]
  cases i
  · exact unique_symmetric last p hr
  rfl

theorem orbit_record {b r : ℝ} (hb : smallKick b) (hr : 0 < r) (last p : ℝ)
    (incoming : Bool) :
    eventRecord r (events last p r b) incoming =
      symbol (if incoming then exclusiveRate last p r / arrivals last p r
        else exclusiveRate last p r) :=
  event_law (event_mass hb hr last p) (unique_mass hb hr last p) incoming

theorem orbit_count {b r : ℝ} (hb : smallKick b) (hr : 0 < r) (last p : ℝ) (n : ℕ) :
    let S := events last p r b
    bitInfo (fun xs : Fin n → Bool => ∏ k, crossingOnly r S true (xs k))
      (fun xs : Fin n → Bool => ∏ k, crossingOnly r S false (xs k)) = 0 :=
  no_count_bits (event_mass hb hr last p) n
end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.event_mass
#print axioms QuantumLearning.Receiver.Decision.Sky.unique_mass
#print axioms QuantumLearning.Receiver.Decision.Sky.orbit_record
#print axioms QuantumLearning.Receiver.Decision.Sky.orbit_count
