import LearnBridgeWeakTensor

/-!
# Bounded control masks including discontinuous contour order tests
-/

open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace QuantumLearning.Calibration.Subsequence
open scoped Classical
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {μ : Measure Ω} {ν : Measure Y} [SFinite μ] [SFinite ν]
  {u : ℕ → Ω → ℂ} {v : ℕ → Y → ℂ} {f : Ω × Y → ℂ} {B C : ℝ}

omit [SFinite μ] in
theorem Stable.piecewise {v : ℕ → Ω → ℂ} (h : Stable μ u) (k : Stable μ v)
    (hu : ∀ n, Measurable (u n)) (hb : ∀ n x, ‖u n x‖ ≤ B)
    (hv : ∀ n, Measurable (v n)) (hc : ∀ n x, ‖v n x‖ ≤ C)
    {s : Set Ω} (hs : MeasurableSet s) :
    Stable μ (fun n => s.piecewise (u n) (v n)) := by
  intro f hf
  have h₁ := hf.indicator hs
  have h₂ := hf.indicator hs.compl
  obtain ⟨A,hA⟩ := cauchySeq_tendsto_of_complete (h _ h₁)
  obtain ⟨C,hC⟩ := cauchySeq_tendsto_of_complete (k _ h₂)
  refine ((hA.add hC).congr fun n => ?_).cauchySeq
  rw [← integral_add (h₁.bdd_mul (hu n).aestronglyMeasurable (Eventually.of_forall (hb n)))
    (h₂.bdd_mul (hv n).aestronglyMeasurable (Eventually.of_forall (hc n)))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ s <;> simp [hx,Set.piecewise]

#print axioms Stable.piecewise

end QuantumLearning.Calibration.Subsequence
