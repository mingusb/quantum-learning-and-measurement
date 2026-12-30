import ReceiverDecisionPulses

/-!
# One schedule for every closed convex decision criterion on the tidal pulses
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

universe v
variable {ι : Type*} [Fintype ι]

def tide_reading {A : Type v} [Fintype A] {u : ι → ℂ} (hu : ∀ i, ‖u i‖ ≤ 1)
    (M : Readout A) := experiment (quadrupole_train hu) (implement M)

theorem tidal_experiment (e : Tape ι) (N : Submodule ℝ (Tape ι)) :
    ∃ (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1),
      (∀ x ∈ N, phase_sum u x = 0) ∧ phase_sum u e = separation e N ∧
      ∀ (A : Type v) [Fintype A] (G : Set (Pair A)), Convex ℝ G → IsClosed G →
      (possible.{0,v} e N G ↔ ∃ M : Readout A, meets (tide_reading hu M) e N G) ∧
      (possible.{0,v} e N G ↔
        ∃ p ∈ G, Valid p ∧ Real.cos (separation e N) ≤ affinity p.1 p.2) := by
  obtain ⟨L,r,hN,he,h⟩ := coherent_enough.{v} e N
  obtain ⟨u,hu,hu'⟩ := decompose_phase L
  refine ⟨u,hu,fun x hx => (hu' x).symm.trans (hN x hx),(hu' e).symm.trans he,?_⟩
  intro A _ G hc hg
  refine ⟨(h A G hc hg).1.trans ?_,(h A G hc hg).2⟩
  have eq (M : Readout A) :
      (experiment r (implement M)).law = (tide_reading hu M).law := by
    funext x
    change outcome (implement M) (rotated (L.eval x)) =
      outcome (implement M) (rotated (phase_sum u x))
    rw [hu']
  simp only [meets,eq]

theorem tidal_success (e : Tape ι) (N : Submodule ℝ (Tape ι)) :
    ∃ (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
      ∀ x ∈ N, (tide_reading hu M).law x false = (1+Real.sin (separation e N))/2 ∧
        (tide_reading hu M).law (x+e) true = (1+Real.sin (separation e N))/2 := by
  obtain ⟨L,hN,he⟩ := choose_phase e N
  obtain ⟨u,hu,hu'⟩ := decompose_phase L
  obtain ⟨hl,hr⟩ := angle_range e N
  obtain ⟨hv,ha⟩ := exact_pair hl hr
  obtain ⟨M,hm⟩ := achieve L hN he _ hv ha.le
  have eq : (tide_reading hu M).law = (coherent L M).law := by
    funext x
    change outcome (implement M) (rotated (phase_sum u x)) = prob M (L.eval x)
    rw [implemented,hu']
  refine ⟨u,hu,M,fun x hx => ?_⟩
  rw [eq,show (coherent L M).law x = _ from congrArg Prod.fst (hm x hx),
    show (coherent L M).law (x+e) = _ from congrArg Prod.snd (hm x hx)]
  simp [binary]

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.tidal_experiment
#print axioms QuantumLearning.Receiver.Decision.tidal_success

