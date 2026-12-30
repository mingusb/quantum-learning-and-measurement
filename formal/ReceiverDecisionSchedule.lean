import ReceiverDecisionAdaptive
import ReceiverDecisionActual

/-!
# Physical field comparison using a single schedule at the 600 exposures
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

universe v
def physicalPhase (u : Index → ℂ) (x : Tape Index) :=
  ∑ i, frequency (mass/2) diameter reduced (u i)
    (fieldAt (mass/2) diameter reduced seconds i x) * seconds i

theorem schedule_phase (u : Index → ℂ) (x : Tape Index) :
    physicalPhase u x = phase_sum u x :=
  Finset.sum_congr rfl (fun i _ => pulse_phase i (u i) (scale_pos i) x)

theorem signal_only (u : Index → ℂ) :
    (∑ i, frequency (mass/2) diameter reduced (u i) (sampled i) * seconds i) =
      phase_sum u earth := by
  simp only [← incident]
  exact schedule_phase _ _

theorem admissible_train {u : Index → ℂ} (hu : ∀ i, ‖u i‖ ≤ 1) :
    Run (Tape Index) Qubit (fun x => rotated (physicalPhase u x)) (fun x y => ‖x-y‖) := by
  simp only [schedule_phase]
  exact physical_train (fun i => (seconds_pos i).le) scale_pos hu

def observe {B : Type v} [Fintype B] {u : Index → ℂ}
    (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout B) :=
  experiment (admissible_train hu) (implement M)

theorem observe_law {B : Type v} [Fintype B] {u : Index → ℂ}
    (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout B) :
    (observe hu M).law = (tide_reading hu M).law := by
  funext x
  change outcome (implement M) (rotated (physicalPhase u x)) =
    outcome (implement M) (rotated (phase_sum u x))
  rw [schedule_phase]

theorem scheduled_decisions (N : Submodule ℝ (Tape Index)) :
    ∃ (u : Index → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1),
      (∀ x ∈ N, physicalPhase u x = 0) ∧ physicalPhase u earth = separation earth N ∧
      ∀ (B : Type v) [Fintype B] (G : Set (Pair B)), Convex ℝ G → IsClosed G →
        (adaptive.{0,v} earth N G ↔ ∃ M : Readout B, meets (observe hu M) earth N G) ∧
        (adaptive.{0,v} earth N G ↔
          ∃ p ∈ G, Valid p ∧ Real.cos (separation earth N) ≤ affinity p.1 p.2) := by
  obtain ⟨u,hu,hn,he,h⟩ := adaptive_schedule.{v} earth N
  refine ⟨u,hu,fun x hx => (schedule_phase u x).trans (hn x hx),
    (schedule_phase u earth).trans he,fun B _ G hc hg => ?_⟩
  rw [(show (∃ M : Readout B, meets (observe hu M) earth N G) ↔
    ∃ M : Readout B, meets (tide_reading hu M) earth N G from by simp only [meets,observe_law])]
  exact h B G hc hg

end QuantumLearning.Receiver.Decision.Confined

#print axioms QuantumLearning.Receiver.Decision.Confined.schedule_phase
#print axioms QuantumLearning.Receiver.Decision.Confined.signal_only
#print axioms QuantumLearning.Receiver.Decision.Confined.admissible_train
#print axioms QuantumLearning.Receiver.Decision.Confined.observe_law
#print axioms QuantumLearning.Receiver.Decision.Confined.scheduled_decisions

