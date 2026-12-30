import ReceiverDecisionSignReceiver

/-!
# A single fixed projection with no false alarms
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


def dark : Readout Bool where
  a i := if i then 0 else 1
  b i := if i then 1 else 0
  c _ := 0
  d _ := 0
  complete x y := by
    rw [Fintype.sum_bool]
    simp [intensity,add_comm]

theorem dark_probability (t : ℝ) : prob dark t true = Real.sin t ^ 2 := by
  simp [prob,intensity,dark]

variable {ι : Type*} [Fintype ι]

theorem dark_reading {u : ι → ℂ} (hu : ∀ i, ‖u i‖ ≤ 1) (x : Tape ι) :
    (tide_reading hu dark).law x true = Real.sin (phase_sum u x)^2 := by
  change outcome (implement dark) (rotated (phase_sum u x)) true = _
  rw [implemented,dark_probability]

theorem signed_schedule (e : Tape ι) (N : Submodule ℝ (Tape ι)) :
    ∃ (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1), ∀ x ∈ N,
      (tide_reading hu dark).law x true = 0 ∧
      (tide_reading hu dark).law (x+e) true = Real.sin (separation e N)^2 ∧
      (tide_reading hu dark).law (x-e) true = Real.sin (separation e N)^2 := by
  obtain ⟨L,hN,he⟩ := choose_phase e N
  obtain ⟨u,hu,hu'⟩ := decompose_phase L
  refine ⟨u,hu,fun x hx => ?_⟩
  simp only [dark_reading,← hu',map_add,map_neg,hN x hx,he,sub_eq_add_neg,zero_add,
    Real.sin_zero,Real.sin_neg,neg_sq,zero_pow (by decide : (2:ℕ) ≠ 0),and_self]

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.dark_probability
#print axioms QuantumLearning.Receiver.Decision.dark_reading
#print axioms QuantumLearning.Receiver.Decision.signed_schedule

