import ReceiverDecisionTrain

/-!
# Sharp decision theorem for the Hamiltonian experiments
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


universe u v
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Type v} [Fintype A]

def possible (e : E) (N : Submodule ℝ E) (G : Set (Pair A)) :=
  ∃ (H F : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (f : E → H)
    (r : Run E H f (fun x y => ‖x-y‖)) (M : Instrument H F A), meets (experiment r M) e N G

theorem coherent_enough (e : E) (N : Submodule ℝ E) :
    ∃ (L : Phase E) (r : realized L), Rejects L N ∧ L.eval e = separation e N ∧
      ∀ (B : Type v) [Fintype B] (G : Set (Pair B)), Convex ℝ G → IsClosed G →
      ((possible.{0,v} e N G ↔ ∃ M : Readout B, meets (experiment r (implement M)) e N G) ∧
      (possible.{0,v} e N G ↔
        ∃ p ∈ G, Valid p ∧ Real.cos (separation e N) ≤ affinity p.1 p.2)) := by
  obtain ⟨L,hN,he⟩ := choose_phase e N
  let r := realization L
  refine ⟨L,r,hN,he,?_⟩
  intro B _ G hc hg
  have h := alternatives L hN he hc hg
  have h1 : possible.{0,v} e N G ↔ ∃ M : Readout B, meets (experiment r (implement M)) e N G := by
    constructor
    · rintro ⟨H,F,hH,iH,hF,iF,f,rr,M,hm⟩
      obtain ⟨U,hU⟩ := h.2.mp ⟨_,hm⟩
      exact ⟨U,by unfold meets; rw [observed]; exact hU⟩
    · rintro ⟨M,hm⟩
      exact ⟨Qubit,Qubit,_,_,_,_,_,r,implement M,hm⟩
  refine ⟨h1,h1.trans ?_⟩
  simp only [meets,observed]
  exact h.2.symm.trans h.1

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.coherent_enough

