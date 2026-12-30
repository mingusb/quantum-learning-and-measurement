import LearnBridgePolar

/-!
# Uniform direction measure and Gaussian radial moments
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {m t : ℕ}

def angularLaw (μ : Measure E) [μ.IsAddHaarMeasure] : Measure (Directions E) :=
  (μ.toSphere Set.univ)⁻¹ • μ.toSphere

theorem sphere_size (μ : Measure E) [μ.IsAddHaarMeasure] :
    0 < μ.toSphere.real Set.univ := by
  exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr μ.toSphere_ne_zero)
    (measure_ne_top _ _)

instance angular_probability : IsProbabilityMeasure (angularLaw μ) where
  measure_univ := by
    rw [angularLaw, _root_.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.mpr μ.toSphere_ne_zero)
      (measure_ne_top _ _)

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E] [CompleteSpace F] in
theorem angular_integral (f : Directions E → F) :
    ∫ u, f u ∂angularLaw μ =
      (μ.toSphere.real Set.univ)⁻¹ • ∫ u, f u ∂μ.toSphere := by
  rw [angularLaw, integral_smul_measure, ENNReal.toReal_inv]
  rfl

theorem polar_weight {f : E → F} {g : Directions E → F} {z : Directions E → ℝ}
    (hf : Integrable f μ) (hd : Module.finrank ℝ E = 2*m) (hm : 0 < m)
    (hz : ∀ u, 0 < z u)
    (h : ∀ (u : Directions E) (r : ℝ), 0 < r →
      f (r • u.val) = (r ^ (2*t) * Real.exp (-(z u) * r ^ 2)) • g u) :
    ∫ x, f x ∂μ =
      ((1/2) * Real.Gamma (↑(m+t:ℕ))) • ∫ u, (z u)⁻¹ ^ (m+t) • g u ∂μ.toSphere := by
  rw [polar_integral hf, ← integral_smul, hd]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  dsimp only
  calc
    _ = ∫ r in Set.Ioi (0:ℝ),
        (r ^ (2*(m+t)-1) * Real.exp (-(z u) * r ^ 2)) • g u := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [h u r hr, smul_smul, ← mul_assoc, ← pow_add, show 2*m - 1 + 2*t = 2*(m+t)-1 by omega]
    _ = _ := by
      rw [integral_smul_const, radial_gamma (by omega) (hz u), smul_smul, mul_assoc, mul_comm]

theorem polar_zero (hd : Module.finrank ℝ E = 2*m) (hm : 0 < m)
    (hf : Integrable (fun x : E => Real.exp (-‖x‖ ^ 2)) μ) :
    (∫ x : E, Real.exp (-‖x‖ ^ 2) ∂μ) = ((1/2) * Real.Gamma m) * μ.toSphere.real Set.univ := by
  have h := polar_weight (t := 0) (g := fun _ => (1:ℝ)) (z := fun _ => (1:ℝ))
    hf hd hm (fun _ => zero_lt_one) (by
      intro u r hr
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere])
  simpa using h

#print axioms angular_probability
#print axioms polar_weight
#print axioms polar_zero

end QuantumLearning.Block.Learn
