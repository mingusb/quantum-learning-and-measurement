import LearnBridgeSeqAdditive

/-!
# Existence of the limiting measure in total variation
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Calibration.Subsequence
open scoped Classical
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type*} {μ : X → Measure Ω} {z : ℕ → X}

namespace Variation

variable [∀ x, IsFiniteMeasure (μ x)] (h : Variation z μ)

def law (h : Variation z μ) : Measure Ω :=
  Measure.ofMeasurable (fun s _ => ENNReal.ofReal (value z μ s))
    (by
      have h0 : value z μ ∅ = 0 :=
        tendsto_nhds_unique (h.tends MeasurableSet.empty) (by simp)
      rw [h0,ENNReal.ofReal_zero])
    (by
      intro f hf hd
      have hs := h.additive hf hd
      rw [← hs.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun i => h.nonneg (hf i)) hs.summable])

theorem apply {s : Set Ω} (hs : MeasurableSet s) :
    h.law s = ENNReal.ofReal (value z μ s) := Measure.ofMeasurable_apply _ hs

theorem finite : IsFiniteMeasure h.law where
  measure_univ_lt_top := by rw [h.apply MeasurableSet.univ]; exact ENNReal.ofReal_lt_top

theorem converges : Converges z μ h.law := by
  intro ε he
  obtain ⟨N,hN⟩ := h.uniform ε he
  refine ⟨N,fun n hn s hs => ?_⟩
  rw [Measure.real,Measure.real,h.apply hs,ENNReal.toReal_ofReal (h.nonneg hs)]
  exact hN n hn s hs

end Variation

theorem Variation.probability [∀ x, IsProbabilityMeasure (μ x)] (h : Variation z μ) :
    IsProbabilityMeasure h.law where
  measure_univ := by
    have h1 : Variation.value z μ Set.univ = 1 :=
      tendsto_nhds_unique (h.tends MeasurableSet.univ) (by simp)
    rw [h.apply MeasurableSet.univ,h1,ENNReal.ofReal_one]

#print axioms Variation.converges
#print axioms Variation.probability

end QuantumLearning.Calibration.Subsequence
