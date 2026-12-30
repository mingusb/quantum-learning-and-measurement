import ReceiverDecisionFamilyBasis

/-!
# A single schedule robust to a convex set of possible incident signals
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Family

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


variable {ι : Type*} [Fintype ι] {S : Set (Tape ι)} {N : Submodule ℝ (Tape ι)}

theorem at_phase {u : ι → ℂ} (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool) (x : Tape ι) :
    (tide_reading hu M).law x = prob M (phase_sum u x) := by
  change outcome (implement M) (rotated (phase_sum u x)) = _
  rw [implemented]

theorem robust (hc : Convex ℝ S) (hb : Small S N) :
    ∃ (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1),
      (∀ x ∈ N, phase_sum u x = 0) ∧
      ∀ e ∈ S, ∀ x ∈ N,
        (1+Real.sin (least S N))/2 ≤ average_success (tide_reading hu (tilted (least S N))) e x ∧
        (1+Real.sin (least S N)^2)/2 ≤ either_sign (tide_reading hu dark) e x := by
  obtain ⟨L,hL,h⟩ := phase_family N hc
  obtain ⟨u,hu,he⟩ := decompose_phase L
  refine ⟨u,hu,fun x hx => (he x).symm.trans (hL x hx),fun e hs x hx => ?_⟩
  have ht := phase_interval hL hb h hs
  have hp : 0 ≤ least S N := Metric.infDist_nonneg
  constructor
  · rw [average_success,at_phase,at_phase,← he,← he,map_add,hL x hx,zero_add,null]
    linarith only [hit hp ht.1 ht.2]
  · have h0 : (tide_reading hu dark).law x false = 1 := by
      rw [at_phase,← he,hL x hx]
      simp [prob,dark,intensity]
    unfold either_sign average_success
    rw [h0,dark_reading,dark_reading,← he,← he,map_add,map_add,map_neg,
      hL x hx,zero_add,zero_add,Real.sin_neg,neg_sq,min_self]
    linarith only [rise hp ht.1 ht.2]

end QuantumLearning.Receiver.Decision.Family

#print axioms QuantumLearning.Receiver.Decision.Family.at_phase
#print axioms QuantumLearning.Receiver.Decision.Family.robust

