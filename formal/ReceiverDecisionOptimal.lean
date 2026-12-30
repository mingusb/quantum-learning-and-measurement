import ReceiverDecisionTide

/-!
# Exact minimax probability for either decision with equal prior probabilities
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def average_success (R : Sensor E Bool) (e x : E) := (R.law x false + R.law (x+e) true)/2

def odds (e : E) (N : Submodule ℝ E) := (1+Real.sin (separation e N))/2

theorem success_bound (R : Sensor E Bool) (e : E) (N : Submodule ℝ E) {p : ℝ}
    (h : ∀ x ∈ N, p ≤ average_success R e x) : p ≤ odds e N := by
  have a : guarantees R e N (2*p-1) := by
    intro x hx
    have ht := (R.normalized x).2
    rw [Fintype.sum_bool] at ht
    have hp := h x hx
    unfold average_success at hp
    linarith only [hp,ht]
  have hh := (discrimination e N _).mp ⟨_,a⟩
  unfold odds
  linarith only [hh]

variable {ι : Type*} [Fintype ι]

theorem probability (e : Tape ι) (N : Submodule ℝ (Tape ι)) (p : ℝ) :
    (∃ (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
      ∀ x ∈ N, p ≤ average_success (tide_reading hu M) e x) ↔ p ≤ odds e N := by
  constructor
  · rintro ⟨u,hu,M,h⟩
    exact success_bound _ e N h
  · intro h
    obtain ⟨u,hu,M,hm⟩ := tidal_success e N
    refine ⟨u,hu,M,fun x hx => ?_⟩
    rw [average_success,(hm x hx).1,(hm x hx).2]
    unfold odds at h
    linarith only [h]

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.success_bound
#print axioms QuantumLearning.Receiver.Decision.probability

