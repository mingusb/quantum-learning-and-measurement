import ReceiverDecisionKeep
import ReceiverDecisionTide

/-!
# The same optimal schedule with growing quantum memory and intermediate instruments
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

universe u v
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Type v} [Fintype A]

def adaptive (e : E) (N : Submodule ℝ E) (G : Set (Pair A)) :=
  ∃ (H F : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (f : E → H)
    (r : History E f (fun x y => ‖x-y‖)) (M : Instrument H F A),
    meets (readHistory r M) e N G

theorem records_iff (e : E) (N : Submodule ℝ E) (G : Set (Pair A))
    (hc : Convex ℝ G) (hg : IsClosed G) :
    adaptive.{0,v} e N G ↔ possible.{0,v} e N G := by
  constructor
  · rintro ⟨H,F,hH,iH,hF,iF,f,r,M,hm⟩
    obtain ⟨_,_,_,_,h⟩ := coherent_enough.{v} e N
    exact (h A G hc hg).2.mpr (records_condition r M hc hg hm)
  rintro ⟨H,F,hH,iH,hF,iF,f,r,M,hm⟩
  exact ⟨H,F,hH,iH,hF,iF,f,original_run r,M,hm⟩

variable {ι : Type*} [Fintype ι]

theorem adaptive_schedule (e : Tape ι) (N : Submodule ℝ (Tape ι)) :
    ∃ (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1),
      (∀ x ∈ N, phase_sum u x = 0) ∧ phase_sum u e = separation e N ∧
      ∀ (B : Type v) [Fintype B] (G : Set (Pair B)), Convex ℝ G → IsClosed G →
        (adaptive.{0,v} e N G ↔ ∃ M : Readout B, meets (tide_reading hu M) e N G) ∧
        (adaptive.{0,v} e N G ↔
          ∃ p ∈ G, Valid p ∧ Real.cos (separation e N) ≤ affinity p.1 p.2) := by
  obtain ⟨u,hu,hn,he,h⟩ := tidal_experiment.{v} e N
  refine ⟨u,hu,hn,he,fun B _ G hc hg => ?_⟩
  rw [records_iff e N G hc hg]
  exact h B G hc hg

end QuantumLearning.Receiver.Decision.Confined

#print axioms QuantumLearning.Receiver.Decision.Confined.records_iff
#print axioms QuantumLearning.Receiver.Decision.Confined.adaptive_schedule

