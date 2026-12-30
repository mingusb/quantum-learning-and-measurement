import LearnBridgeLaplace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Angular and radial integrals for the conditional estimator
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Directions (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

theorem polar_integral {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → F}
    (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∫ u : Directions E, (∫ r in Set.Ioi (0:ℝ),
      r ^ (Module.finrank ℝ E - 1) • f (r • (u : E))) ∂μ.toSphere := by
  let g : Directions E × Set.Ioi (0:ℝ) → F := fun p => f (p.2.val • p.1.val)
  have he : g ∘ homeomorphUnitSphereProd E = f ∘ Subtype.val := by
    funext x
    dsimp only [Function.comp_apply, g]
    rw [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr x.property)]
  have hm := μ.measurePreserving_homeomorphUnitSphereProd
  have hi : Integrable g (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
    rw [← hm.integrable_comp_emb (Homeomorph.measurableEmbedding _), he,
      ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hf.integrableOn
  calc
    _ = ∫ x : ({(0)}ᶜ : Set E), f x.val ∂(μ.comap (↑)) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
    _ = ∫ p, g p ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
      have h := hm.integral_comp (Homeomorph.measurableEmbedding _) g
      change (∫ x : ({(0)}ᶜ : Set E), (f ∘ Subtype.val) x ∂(μ.comap (↑))) = _
      rw [← he]
      exact h
    _ = _ := by
      rw [integral_prod g hi]
      apply integral_congr_ae
      refine ae_of_all _ fun u => ?_
      simp only [Measure.volumeIoiPow, ENNReal.ofReal, g]
      rw [integral_withDensity_eq_integral_smul,
        integral_subtype_comap measurableSet_Ioi fun a =>
          Real.toNNReal (a ^ (Module.finrank ℝ E - 1)) • f (a • u.val),
        setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_]
      · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _)]
      · exact (measurable_subtypeVal.pow_const _).real_toNNReal

theorem radial_gamma {b : ℕ} (hb : 0 < b) {z : ℝ} (hz : 0 < z) :
    (∫ r in Set.Ioi (0:ℝ), r ^ (2*b - 1) * Real.exp (-z * r ^ 2)) =
      z⁻¹ ^ b * (1/2) * Real.Gamma b := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (q := ((2*b - 1 : ℕ):ℝ))
    (show (0:ℝ) < 2 by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (2*b-1)]) hz
  have he : (((2*b - 1 : ℕ):ℝ) + 1) / 2 = b := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]
    norm_num
  rw [neg_div, he, Real.rpow_neg hz.le, Real.rpow_natCast, ← inv_pow] at h
  simpa only [Real.rpow_natCast, Real.rpow_two] using h

#print axioms polar_integral
#print axioms radial_gamma

end QuantumLearning.Block.Learn
