import ReceiverDecisionDual

/-!
# Choose the phase once for all finite decisions
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem phases (e : E) (N : Submodule ℝ E) (a : ℝ)
    (ha : 0 ≤ a) (hb : a ≤ Metric.infDist e (N : Set E)) :
    ∃ L : Phase E, Rejects L N ∧ L.eval e = a := by
  obtain ⟨L,hL,h⟩ := phase_max e N
  rw [← h] at hb
  by_cases hp : L.eval e = 0
  · exact ⟨L,hL,le_antisymm (hp.le.trans ha) hb⟩
  have ht := lt_of_le_of_ne (ha.trans hb) (Ne.symm hp)
  let c := a/L.eval e
  have hc : 0 ≤ c := div_nonneg ha ht.le
  have hd : c ≤ 1 := (div_le_one ht).mpr hb
  let g := c • L.eval
  have hg (x : E) : |g x| ≤ ‖x‖ := by
    change |c * L.eval x| ≤ _
    rw [abs_mul,abs_of_nonneg hc]
    exact (mul_le_of_le_one_left (abs_nonneg _) hd).trans (L.bound x)
  refine ⟨⟨g,hg⟩,fun x hx => ?_,?_⟩
  · change c*L.eval x = _
    rw [hL x hx,mul_zero]
  · exact div_mul_cancel₀ a hp

theorem choose_phase (e : E) (N : Submodule ℝ E) :
    ∃ L : Phase E, Rejects L N ∧ L.eval e = separation e N :=
  phases e N _ (angle_range _ _).1 (min_le_left _ _)

theorem constant_phase (L : Phase E) {N : Submodule ℝ E} (h : Rejects L N)
    (e : E) {x : E} (hx : x ∈ N) : L.eval x = 0 ∧ L.eval (x+e) = L.eval e :=
  ⟨h x hx,by rw [map_add,h x hx,zero_add]⟩

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.phases
#print axioms QuantumLearning.Receiver.Decision.choose_phase
#print axioms QuantumLearning.Receiver.Decision.constant_phase

