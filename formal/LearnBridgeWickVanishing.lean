import LearnBridgeWickCubature

/-!
# Conditioning on a fixed measurement tree preserves vanishing tests
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace During

open Control.Readout (Detector effect state)
open Control.Feedback (Instrument)
open scoped Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {G B C a b c : ℝ} {L K : List (Stamp ι)} {d : Bool} {P Q : Spectrum ι M}
open Readout (Budget)
open Control.Feedback (Stack exitAt enter branches exit_branches branches_small multiplex small_comp)
open Control.Probe (Op)
variable {I : Type} [Fintype I]

open ProbabilityTheory Calibration
open Control.Feedback (comp_apply real_integrable real_integral mix_vanishing)
variable {X : Type} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {D : X → Spectrum ι M} {A : Budget ι G} {μ : X → Measure Ω} {ν : Measure Y}
    {l r : ℝ} [FiniteDimensional ℂ H] [FiniteDimensional ℂ F]
    {v : Hold ι H}

omit [FiniteDimensional ℂ F] in
theorem terminal_dominated (S : Program ι H) (B : Detector Ω H F)
    (hf : ∀ x, IsFiniteMeasure (μ x))
    (law : ∀ x s, MeasurableSet s →
      (μ x).real s = value A (D x) ((v.advance S l r).push (B.branch s))) :
    Calibration.Dominated μ := by
  let u := v.cap^2 * Real.exp (Receiver.growth M G)
  have hu : 0 ≤ u := by unfold u; positivity
  refine ⟨ENNReal.ofReal u • B.traceMeasure,⟨?_⟩,fun x => Measure.le_iff.mpr fun s hs => ?_⟩
  · rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have := hf x
  rw [smul_apply,smul_eq_mul,B.trace_apply hs,← ENNReal.ofReal_mul hu,mul_comm u,
    ← ENNReal.ofReal_toReal (measure_ne_top (μ x) s)]
  refine ENNReal.ofReal_le_ofReal ?_
  change (μ x).real s ≤ _
  rw [law x s hs]
  exact (step_bound A (D x) v S l r (B.branch s)).trans
    (mul_le_mul_of_nonneg_right (Detector.opNorm_trace _ _) hu)

theorem Tree.vanishing (h : Tree D A r l v μ) : Vanishing μ := by
  induction h with
  | endAt _ v S B hf law => exact (terminal_dominated S B hf law).vanishing
  | @branch H F _ _ _ _ _ _ _ _ l b hl hr v S Y _ ν _ I K tail ih =>
    exact mix_vanishing K ih (I.weight_integrable.mul_const _)
      (Realized.branch_bound S I K (fun y => (tail y).realized))

theorem Tree.event {u : H} (hu : ‖u‖ = 1)
    (h : Tree D A 1 0 (Hold.start u) μ) (x y : X) {s : Set Ω} (hs : MeasurableSet s) :
    |(μ x).real s - (μ y).real s| ≤ eventDistance G (D x) (D y) := by
  obtain ⟨W,he⟩ := h.realized.reduce (fun j : Bool => if j then x else y) hs
  have hx : W.run A (D x) 0 1 (Hold.start u) = (μ x).real s := he true
  have hy : W.run A (D y) 0 1 (Hold.start u) = (μ y).real s := he false
  rw [← hx,← hy]
  exact W.event_gap A _ hu _

#print axioms terminal_dominated
#print axioms Tree.vanishing
#print axioms Tree.event

end During
end Wick
end QuantumLearning.Stationary
