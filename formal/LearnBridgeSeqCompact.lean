import LearnBridgeRecordReduction

/-!
# Equicontinuity on a totally bounded family turns pointwise Cauchy into uniform Cauchy
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Calibration.Subsequence
open scoped Classical
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type*} {μ : X → Measure Ω} {z : ℕ → X}

theorem compactTests {E : Type*} [PseudoMetricSpace E] {s : Set E} (hs : TotallyBounded s)
    (f : ℕ → E → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hl : ∀ n x y, |f n x - f n y| ≤ c * dist x y)
    (hf : ∀ y ∈ s, CauchySeq (fun n => f n y)) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ x ∈ s, |f n x - f m x| < ε := by
  obtain ⟨t,ht,ht',hcov⟩ := Metric.finite_approx_of_totallyBounded hs
    (ε/3 / (c+1)) (by positivity)
  choose! k hk using fun y hy => Metric.cauchySeq_iff.mp (hf y (ht hy)) (ε/3) (by positivity)
  refine ⟨ht'.toFinset.sup k,fun n hn m hm x hx => ?_⟩
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hcov hx)
  obtain ⟨hyt,hxy⟩ := Set.mem_iUnion.mp hy
  have hle : k y ≤ ht'.toFinset.sup k := le_sup (f := k) (ht'.mem_toFinset.mpr hyt)
  have hmid := hk y hyt n (hle.trans hn) m (hle.trans hm)
  rw [Real.dist_eq] at hmid
  have hdist := (lt_div_iff₀ (by positivity : 0 < c+1)).mp (Metric.mem_ball.mp hxy)
  have hn' := hl n x y
  have hm' := hl m x y
  rw [abs_lt] at hmid ⊢
  obtain ⟨hn₁,hn₂⟩ := abs_le.mp hn'
  obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm'
  constructor <;> linarith [dist_nonneg (x := x) (y := y)]

#print axioms compactTests

end QuantumLearning.Calibration.Subsequence
