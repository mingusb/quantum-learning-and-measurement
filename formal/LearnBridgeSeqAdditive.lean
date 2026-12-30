import LearnBridgeSeqLimit

/-!
# Countable additivity of the limiting event functional
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Calibration.Subsequence
open scoped Classical
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type*} {μ : X → Measure Ω} {z : ℕ → X}

namespace Variation

variable {f : ℕ → Set Ω} (h : Variation z μ)
  (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Function.onFun Disjoint f))

def cut (f : ℕ → Set Ω) (L : Finset ℕ) := ⋃ i ∈ L, f i

include hf in
theorem cut_measurable (L : Finset ℕ) : MeasurableSet (cut f L) :=
  MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ => hf i))

include hd hf in
theorem union_limit (ν : Measure Ω) [IsFiniteMeasure ν] :
    Tendsto (fun L => ν.real (cut f L)) atTop (𝓝 (ν.real (⋃ i, f i))) := by
  have hh : HasSum (fun i => ν (f i)) (ν (⋃ i, f i)) := by
    rw [measure_iUnion hd hf]
    exact CompleteLattice.summable.hasSum
  have ht := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp hh
  refine ht.congr (fun L => ?_)
  change (∑ i ∈ L, ν (f i)).toReal = _
  rw [Measure.real,cut,measure_biUnion_finset (fun i _ j _ hij => hd hij) (fun i _ => hf i)]

include h hf hd
variable [∀ x, IsFiniteMeasure (μ x)]

theorem finite_sum (L : Finset ℕ) : value z μ (cut f L) = ∑ i ∈ L, value z μ (f i) := by
  refine tendsto_nhds_unique (h.tends (cut_measurable hf L)) ?_
  refine (tendsto_finsetSum (f := fun i n => (μ (z n)).real (f i)) L
    (fun i _ => h.tends (hf i))).congr (fun n => ?_)
  rw [cut,measureReal_biUnion_finset (fun i _ j _ hij => hd hij) (fun i _ => hf i)]

theorem additive : HasSum (fun i => value z μ (f i)) (value z μ (⋃ i, f i)) := by
  have ht := h.transfer (cut_measurable hf) (MeasurableSet.iUnion hf)
    (l := atTop) (fun n => union_limit hf hd (μ (z n)))
  exact ht.congr ((h.finite_sum hf hd))

#print axioms additive

end Variation

end QuantumLearning.Calibration.Subsequence
