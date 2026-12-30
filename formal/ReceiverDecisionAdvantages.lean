import ReceiverDecisionProgrammed
import ReceiverDecisionSameSettings

/-!
# Two optimal tests on the stored waveform, with both physical backgrounds unknown
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

def baseline (z : ℂ) := programme (fun _ => z)

def excess (R : Sensor (Tape Index) Bool) (z : ℂ) :=
  average_success R (programme stored) (baseline z) - 1/2

def eitherExcess (R : Sensor (Tape Index) Bool) (z : ℂ) :=
  either_sign R (programme stored) (baseline z) - 1/2

theorem baseline_mem (z : ℂ) : baseline z ∈ offsetSpace :=
  (offset_exact _).mpr ⟨z,rfl⟩

theorem shifted_wave (z : ℂ) :
    baseline z + programme stored = programme (fun t => z+stored t) ∧
    baseline z - programme stored = programme (fun t => z-stored t) := by
  rw [baseline,← map_add,← map_sub]
  exact ⟨rfl,rfl⟩

theorem known_ceiling {R : Sensor (Tape Index) Bool} {p : ℝ}
    (h : ∀ z, p ≤ excess R z) : p ≤ odds earth offsetSpace - 1/2 := by
  rw [le_sub_iff_add_le]
  apply success_bound R
  intro x hx
  obtain ⟨z,rfl⟩ := (offset_exact x).mp hx
  have h' := h z
  rw [excess,csv_to_receiver] at h'
  exact (le_sub_iff_add_le.mp h')

theorem either_ceiling {R : Sensor (Tape Index) Bool} (hr : Kept R) {p : ℝ}
    (h : ∀ z, p ≤ eitherExcess R z) : p ≤ signOdds earth offsetSpace - 1/2 := by
  rw [le_sub_iff_add_le]
  apply (hidden_sign earth offsetSpace _).2.mp
  refine ⟨R,hr,?_⟩
  intro x hx
  obtain ⟨z,rfl⟩ := (offset_exact x).mp hx
  have h' := h z
  rw [eitherExcess,csv_to_receiver] at h'
  exact (le_sub_iff_add_le.mp h')

theorem admissible_readout {u : Index → ℂ} (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool) :
    Kept (observe hu M) := by
  have he : observe hu M = tide_reading hu M := by
    unfold observe tide_reading
    simp only [experiment,schedule_phase]
  rw [he]
  exact .fixed (include_fixed (prescribed hu M))

theorem achieved :
    ∃ (u : Index → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
      Kept (observe hu M) ∧ Kept (observe hu dark) ∧
      ∀ z : ℂ, excess (observe hu M) z = odds earth offsetSpace - 1/2 ∧
        eitherExcess (observe hu dark) z = signOdds earth offsetSpace - 1/2 ∧
        (observe hu dark).law (baseline z) true = 0 := by
  obtain ⟨u,hu,M,h⟩ := optimal_both offsetSpace
  refine ⟨u,hu,M,admissible_readout hu M,admissible_readout hu dark,fun z => ?_⟩
  obtain ⟨h₁,h₂,_,h₃⟩ := h _ (baseline_mem z)
  rw [excess,eitherExcess,csv_to_receiver,h₁,h₂]
  exact ⟨rfl,rfl,h₃⟩

end QuantumLearning.Receiver.Decision.Confined

#print axioms QuantumLearning.Receiver.Decision.Confined.baseline_mem
#print axioms QuantumLearning.Receiver.Decision.Confined.shifted_wave
#print axioms QuantumLearning.Receiver.Decision.Confined.known_ceiling
#print axioms QuantumLearning.Receiver.Decision.Confined.either_ceiling
#print axioms QuantumLearning.Receiver.Decision.Confined.admissible_readout
#print axioms QuantumLearning.Receiver.Decision.Confined.achieved

