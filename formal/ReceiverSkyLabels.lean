import ReceiverSkySufficient
import ReceiverSkyTagLaw
import ReceiverSkyOrbitBit

/-!
# The conditional area experiment and its exact three-outcome reduction at every epoch
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open MeasureTheory QuantumLearning.Tidal.Flow

def observableLabels (r : ℝ) (S : Bool → Set ℂ) (i : Bool) :=
  conditionalLabels r (S i) (mark S)

theorem record_distribution {b r : ℝ} (hb : smallKick b) (hr : 0 < r) (last p : ℝ) :
    let S := events last p r b
    (∀ j, MeasurableSet (mark S ⁻¹' {j})) ∧
    observableLabels r S = eventRecord r S true ∧
    observableLabels r S = symbol (exclusiveRate last p r / arrivals last p r) := by
  intro S
  have hs := orbit_meas hb last p r
  obtain ⟨a,b',_,_⟩ := share_intervals (unique_range last p hr) (count_bounds last p hr)
  have he : observableLabels r S = symbol (exclusiveRate last p r / arrivals last p r) :=
    funext (mark_law hs (event_mass hb hr last p) (unique_mass hb hr last p) (a.trans b'))
  refine ⟨mark_meas (fun i => (hs i).1),?_,he⟩
  rw [he]
  exact (orbit_record hb hr last p true).symm

theorem every_label_readout {A : Type*} [Fintype A] {b r : ℝ} (hb : smallKick b)
    (hr : 0 < r) (last p : ℝ) {f : ℂ → A} (hf : ∀ i, MeasurableSet (f ⁻¹' {i})) :
    let S := events last p r b
    ∃ k : Pointer → A → ℝ, (∀ j, Law (k j)) ∧
      ∀ i a, ∑ j, observableLabels r S i j * k j a = conditionalLabels r (S i) f a := by
  intro S
  have hs := orbit_meas hb last p r
  have hv := event_mass hb hr last p
  have hw := unique_mass hb hr last p
  obtain ⟨x,y,_,_⟩ := share_intervals (unique_range last p hr) (count_bounds last p hr)
  have he := (record_distribution hb hr last p).2.2
  refine ⟨recoverLabels r S f,recovery_law hs hv hw x y hf,?_⟩
  unfold S
  rw [he]
  exact label_recovery hs hv hw x y hf

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.record_distribution
#print axioms QuantumLearning.Receiver.Decision.Sky.every_label_readout
