import LearnBridgeSeqVariation

/-!
# The uniform limit of the event probabilities
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Calibration.Subsequence
open scoped Classical
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type*} {μ : X → Measure Ω} {z : ℕ → X}

def Converges (z : ℕ → X) (μ : X → Measure Ω) (ν : Measure Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ s : Set Ω, MeasurableSet s →
    |(μ (z n)).real s - ν.real s| < ε

namespace Variation

def value (z : ℕ → X) (μ : X → Measure Ω) (s : Set Ω) :=
  limUnder atTop (fun n => (μ (z n)).real s)

variable {s : Set Ω} (h : Variation z μ)
include h

theorem tends (hs : MeasurableSet s) :
    Tendsto (fun n => (μ (z n)).real s) atTop (𝓝 (value z μ s)) := by
  have hc : CauchySeq (fun n => (μ (z n)).real s) := by
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨N,hN⟩ := h ε he
    refine ⟨N,fun i hi j hj => ?_⟩
    rw [Real.dist_eq]
    exact hN i hi j hj s hs
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  rw [value,hx.limUnder_eq]
  exact hx

theorem nonneg (hs : MeasurableSet s) : 0 ≤ value z μ s :=
  ge_of_tendsto (h.tends hs) (Eventually.of_forall fun _ => measureReal_nonneg)

theorem uniform (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ s : Set Ω, MeasurableSet s →
      |(μ (z n)).real s - value z μ s| < ε := by
  obtain ⟨N,hN⟩ := h (ε/2) (half_pos he)
  refine ⟨N,fun n hn s hs => lt_of_le_of_lt ?_ (half_lt_self he)⟩
  refine le_of_tendsto ((tendsto_const_nhds (x := (μ (z n)).real s)).sub (h.tends hs)).abs ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  exact (hN n hn m hm s hs).le

theorem transfer {I : Type*} {l : Filter I} {s : I → Set Ω} {t : Set Ω}
    (hs : ∀ i, MeasurableSet (s i)) (ht : MeasurableSet t)
    (hl : ∀ n, Tendsto (fun i => (μ (z n)).real (s i)) l (𝓝 ((μ (z n)).real t))) :
    Tendsto (fun i => value z μ (s i)) l (𝓝 (value z μ t)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := h.uniform (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (hl N) (ε/3) (by positivity)] with i hi
  rw [Real.dist_eq] at hi ⊢
  obtain ⟨hl,hu⟩ := abs_lt.mp hi
  obtain ⟨hl₁,hu₁⟩ := abs_lt.mp (hN N le_rfl _ (hs i))
  obtain ⟨hl₂,hu₂⟩ := abs_lt.mp (hN N le_rfl _ ht)
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

#print axioms uniform
#print axioms transfer

end Variation

end QuantumLearning.Calibration.Subsequence
