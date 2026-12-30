import LearnBridgeSeqCompact

/-!
# Total variation Cauchy characterized by every moving sequence of events
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Calibration.Subsequence
open scoped Classical
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type*} {μ : X → Measure Ω} {z : ℕ → X}

def Variation (z : ℕ → X) (μ : X → Measure Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ s : Set Ω, MeasurableSet s →
    |(μ (z n)).real s - (μ (z m)).real s| < ε

namespace Variation

theorem varying (h : Variation z μ) {i j : ℕ → ℕ} (hi : ∀ n, n ≤ i n) (hj : ∀ n, n ≤ j n)
    {s : ℕ → Set Ω} (hs : ∀ n, MeasurableSet (s n)) :
    Tendsto (fun n => (μ (z (i n))).real (s n) - (μ (z (j n))).real (s n))
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := h ε he
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.dist_eq,sub_zero]
  exact hN _ (hn.trans (hi n)) _ (hn.trans (hj n)) _ (hs n)

theorem of_varying (h : ∀ i j : ℕ → ℕ, (∀ n, n ≤ i n) → (∀ n, n ≤ j n) →
    ∀ s : ℕ → Set Ω, (∀ n, MeasurableSet (s n)) →
      Tendsto (fun n => (μ (z (i n))).real (s n) - (μ (z (j n))).real (s n))
        atTop (𝓝 0)) :
    Variation z μ := by
  by_contra hh
  unfold Variation at hh
  push Not at hh
  obtain ⟨ε,he,hN⟩ := hh
  choose i hi j hj s hs hf using hN
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (h i j hi hj s hs) ε he).exists
  rw [Real.dist_eq,sub_zero] at hn
  exact (not_lt.mpr (hf n)) hn

#print axioms of_varying

end Variation

end QuantumLearning.Calibration.Subsequence
