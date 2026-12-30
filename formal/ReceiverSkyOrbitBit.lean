import ReceiverSkyDirection
import ReceiverSkyLaunch

/-!
# One bit of direction attains the full optimum for two Earth positions
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open MeasureTheory QuantumLearning.Tidal.Flow

def tag (last p : ℝ) :=
  direction (Uniform.experiment last p) (Uniform.experiment last (p+π/2))

def bestGuess (last p r : ℝ) :=
  (1 + exclusiveRate last p r / arrivals last p r)/2

theorem orbit_direction {b r : ℝ} (hb : smallKick b) (hr : 0 < r) (last p : ℝ) :
    let S := events last p r b
    let v := arrivals last p r
    (∀ a : ℝ, a ≠ 0 → ∀ z : ℂ, a • z ∈ tag last p ↔ z ∈ tag last p) ∧
    MeasurableSet (tag last p) ∧
    accuracy r v (S true) (S false) (tag last p) = bestGuess last p r ∧
    (∀ D : Set ℂ, MeasurableSet D →
      accuracy r v (S true) (S false) D ≤ bestGuess last p r) ∧
    25845/10^39 < 2*bestGuess last p r-1 ∧
      2*bestGuess last p r-1 < 19335/10^38 := by
  intro S v
  obtain ⟨hs,hsr⟩ := orbit_meas hb last p r true
  obtain ⟨ht,htr⟩ := orbit_meas hb last p r false
  have hv : Grain.fraction r (S false) = v := event_mass hb hr last p false
  have hw : Grain.fraction r (S true \ S false) = exclusiveRate last p r :=
    unique_mass hb hr last p true
  obtain ⟨a,b',_,hl,hh⟩ := share_intervals (unique_range last p hr) (count_bounds last p hr)
  have hp : 0 < v := a.trans b'
  have hm : MeasurableSet (tag last p) := direction_meas _ _
  have htwin := orbit_sets hb last p r
  have h1 : S true \ S false ⊆ tag last p := by
    unfold S
    rw [htwin.1,htwin.2]
    exact direction_contains _ _ r
  have h2 : S false \ S true ⊆ (tag last p)ᶜ := by
    unfold S
    rw [htwin.1,htwin.2]
    exact direction_avoids _ _ r
  refine ⟨fun _ ha => direction_line _ _ ha, hm,
    decision_exact hs ht hm hsr htr hv hw hp h1 h2,
    fun _ hD => decision_ceiling hs ht hD hsr htr hv hw hp,?_⟩
  have e : 2*bestGuess last p r-1 = exclusiveRate last p r/arrivals last p r := by
    unfold bestGuess
    ring
  rw [e]
  exact ⟨hl,hh⟩

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.orbit_direction
