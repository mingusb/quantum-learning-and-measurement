import CombFactorTrials

/-!
# Polynomial approximants on the closed disk

Analyticity on a neighborhood gives a Cauchy expansion on a slightly
larger disk. Restricting its partial sums yields uniform approximation
all the way to the reference. The dimensions are fixed.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

open Metric MeasureTheory Polynomial Real
open scoped Matrix.Norms.Elementwise

variable {I : Type} [Fintype I]

open scoped NNReal ENNReal

theorem scalar_expansion {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f disk) :
    ∃ c : ℕ → ℂ, TendstoUniformlyOn
      (fun n z => ∑ i : Fin n, z ^ (i : ℕ) * c i) f atTop disk := by
  obtain ⟨e, he, h⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (isOpen_analyticAt ℂ f) (show disk ⊆ {z | AnalyticAt ℂ f z} from fun _ => hf _)
  rw [thickening_closedBall he zero_le_one] at h
  let r : ℝ≥0 := ⟨1 + e/2, by positivity⟩
  let r' : ℝ≥0 := ⟨1 + e/4, by positivity⟩
  have hr : (r : ℝ) < e + 1 := by change 1 + e/2 < _; linarith
  have hp : 0 < r := by change (0:ℝ) < 1 + e/2; positivity
  have hu : (r' : ℝ≥0∞) < r := ENNReal.coe_lt_coe.mpr
    (by change 1 + e/4 < 1 + e/2; linarith)
  have ht : (1:ℝ) < r' := by change (1:ℝ) < 1 + e/4; linarith
  have hd : DifferentiableOn ℂ f (closedBall 0 (r:ℝ)) :=
    fun z hz => (show AnalyticAt ℂ f z from h (closedBall_subset_ball hr hz)).differentiableWithinAt
  have ha := ((hd.hasFPowerSeriesOnBall hp).tendstoUniformlyOn' hu).mono (closedBall_subset_ball ht)
  refine ⟨(cauchyPowerSeries f 0 (r:ℝ)).coeff, ?_⟩
  simpa only [sub_zero, FormalMultilinearSeries.partialSum,
    FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, ← Fin.sum_univ_eq_sum_range]
    using ha

def analyticPoly {n : ℕ} (C : Fin n → Matrix I I ℂ) (z : ℂ) : Matrix I I ℂ :=
  ∑ i : Fin n, z ^ (i:ℕ) • C i

omit [Fintype I] in
theorem analyticPoly_rational {n : ℕ} (C : Fin n → Matrix I I ℂ) :
    RationalMatrix (analyticPoly C) := by
  intro i j
  refine ⟨∑ k : Fin n, X ^ (k:ℕ) * Polynomial.C (C k i j), 1, fun _ _ => by simp, ?_⟩
  intro z
  simp only [analyticPoly, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C, eval_one, div_one]

theorem AnalyticMatrix.expansion {M : ℂ → Matrix I I ℂ} (hm : AnalyticMatrix M) :
    ∃ C : (n : ℕ) → Fin n → Matrix I I ℂ,
      TendstoUniformlyOn (fun n => analyticPoly (C n)) M atTop disk := by
  choose c hc using fun i j => scalar_expansion (hm i j)
  refine ⟨fun _ k => Matrix.of fun i j => c i j k, ?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  have hh := half_pos he
  have ht : ∀ᶠ n in atTop, ∀ i j, ∀ z ∈ disk,
      dist (M z i j) (∑ k : Fin n, z ^ (k:ℕ) * c i j k) < ε/2 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      Metric.tendstoUniformlyOn_iff.mp (hc i j) _ hh
  filter_upwards [ht] with n hn
  intro z hz
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self he)
  rw [Matrix.norm_le_iff hh.le]
  intro i j
  simpa only [dist_eq_norm, Matrix.sub_apply, analyticPoly, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] using (hn i j z hz).le

end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.scalar_expansion
#print axioms QuantumLearning.CombFactor.AnalyticMatrix.expansion
