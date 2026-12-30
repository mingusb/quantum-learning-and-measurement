import LearnBridgePairing
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Stability of scalar tests and moments under bounded pointwise limits
-/

open MeasureTheory Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest

variable {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]

variable {G : ℕ → (∀ i, X i) → ℝ} {F : (∀ i, X i) → ℝ}

theorem oneNorm_limit (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hm : ∀ k, Measurable (G k)) (hb : ∀ k x, |G k x| ≤ 1)
    (ht : ∀ x, Tendsto (fun k => G k x) atTop (𝓝 (F x))) :
    Tendsto (fun k => oneNorm μ (G k)) atTop (𝓝 (oneNorm μ F)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun k => (continuous_abs.measurable.comp (hm k)).aestronglyMeasurable) (integrable_const _)
  · intro k
    exact Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, Function.comp_apply, abs_abs] using hb k x
  · exact Eventually.of_forall fun x => (ht x).abs

theorem squareMean_limit (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hm : ∀ k, Measurable (G k)) (hb : ∀ k x, |G k x| ≤ 1)
    (ht : ∀ x, Tendsto (fun k => G k x) atTop (𝓝 (F x))) :
    Tendsto (fun k => squareMean μ (G k)) atTop (𝓝 (squareMean μ F)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun k => ((hm k).pow_const 2).aestronglyMeasurable) (integrable_const _)
  · intro k
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hb k x)
  · exact Eventually.of_forall fun x => (ht x).pow 2

theorem difference_limit (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hm : ∀ k, Measurable (G k)) (hb : ∀ k x, |G k x| ≤ 1)
    (hf : Measurable F) (hu : ∀ x, |F x| ≤ 1)
    (ht : ∀ x, Tendsto (fun k => G k x) atTop (𝓝 (F x))) :
    Tendsto (fun k => oneNorm μ (fun x => G k x - F x)) atTop (𝓝 0) := by
  have hh : (0 : ℝ) = ∫ _x, (0 : ℝ) ∂Measure.pi μ := by simp
  rw [hh]
  apply tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
    (fun k => (continuous_abs.measurable.comp ((hm k).sub hf)).aestronglyMeasurable) (integrable_const _)
  · intro k
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, Function.comp_apply, abs_abs]
    rw [Pi.sub_apply]
    exact (abs_sub _ _).trans (by linarith only [hb k x, hu x])
  · refine Eventually.of_forall fun x => ?_
    simpa only [sub_self, abs_zero, Function.comp_apply, Pi.sub_apply] using
      ((ht x).sub (tendsto_const_nhds (x := F x))).abs

#print axioms oneNorm_limit
#print axioms squareMean_limit
#print axioms difference_limit

end QuantumLearning.ProductTest
