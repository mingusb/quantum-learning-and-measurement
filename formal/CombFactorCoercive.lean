import CombFactorPositive

/-!
# Cost control under a uniform positive lower bound

The quadratic term absorbs the linear term by a scalar square after
contracting the tester. The bound is uniform over tester memory sizes.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix MeasureTheory Real
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Topology

variable {I R : Type} [Fintype I] [Fintype R]

theorem cyclic_test (T : Matrix R I ℂ) (Z D : Matrix I I ℂ) :
    trace (Tᴴ * T * Z * D) = trace ((T * Z) * (D * Tᴴ)) := by
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm Tᴴ]
  simp only [Matrix.mul_assoc]

theorem cyclic_quadratic (T : Matrix R I ℂ) (Z J : Matrix I I ℂ) :
    trace (Tᴴ * T * Z * J * Zᴴ) = trace (T * Z * J * (T * Z)ᴴ) := by
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm Tᴴ]
  simp only [Matrix.mul_assoc]

theorem cyclic_linear (T : Matrix R I ℂ) (Z D : Matrix I I ℂ) :
    (trace (Tᴴ * T * Z * D)).re ≤ ‖T * Z‖ * (‖D‖ * ‖T‖) := by
  rw [cyclic_test]
  apply (le_abs_self _).trans
  apply (Complex.abs_re_le_norm _).trans
  apply (Matrix.norm_trace_mul_le_frobenius_norm _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [Matrix.frobenius_norm_conjTranspose] using Matrix.frobenius_norm_mul D Tᴴ

variable [DecidableEq I] {κ c : ℝ}

theorem dualPoint_positive_bound (hc : 0 < c) (T : Matrix R I ℂ)
    {J : Matrix I I ℂ} (hj : Dominates J c) (L Z : Matrix I I ℂ) :
    dualPoint (Tᴴ * T) J Z ≤
      (‖T‖^2 / c) * ‖J - L‖^2 + 2 * (trace (Tᴴ * T * Z * L)).re := by
  have hh := trace_swap_re (Matrix.posSemidef_conjTranspose_mul_self T) J Z
  rw [hj.hermitian.eq] at hh
  rw [dualPoint, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add,
    Complex.sub_re, Complex.add_re, ← Matrix.mul_assoc, ← Matrix.mul_assoc _ J,
    hh, ← Matrix.mul_assoc _ _ Zᴴ, ← Matrix.mul_assoc _ Z J, cyclic_quadratic]
  have ht := cyclic_linear T Z (J - L)
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at ht
  have hs : 2 * (‖T * Z‖ * (‖J - L‖ * ‖T‖)) ≤
      c * ‖T * Z‖^2 + (‖T‖^2 / c) * ‖J - L‖^2 := by
    field_simp
    linarith only [sq_nonneg (c * ‖T * Z‖ - ‖J - L‖ * ‖T‖)]
  linarith only [ht, hs, hj.quadratic (T * Z)]

/-- The integrated linear reference term always vanishes. -/
theorem reference_zero (hk : 0 < κ) (F L : Matrix I I ℂ) (hl : L.IsHermitian)
    {Z : ℝ → Matrix I I ℂ} (hz : Admissible Z) :
    let g := fun x => (trace (F * Z x * L)).re
    Integrable g ∧ (∫ x, g x) = 0 := by
  simpa only [Matrix.mul_one, hl.eq] using
    mixed_zero hk F (analytic_const (1 : Matrix I I ℂ)).transfer L hz

/-- Finiteness and quantitative control in terms of the real-line
square-integral of the displacement from the reference. -/
theorem score_positive_bound (hk : 0 < κ) (hc : 0 < c) (T : Matrix R I ℂ)
    {J : ℂ → Matrix I I ℂ} (hj : ContinuousOn J boundary)
    (hb : ∀ z ∈ boundary, Dominates (J z) c)
    (hi : Integrable (fun x => ‖J (cayley κ x) - J 1‖^2))
    {Z : ℝ → Matrix I I ℂ} (hz : Admissible Z) :
    score κ (Tᴴ * T) J Z ≤ (‖T‖^2 / c) * (∫ x, ‖J (cayley κ x) - J 1‖^2) / (2 * π) := by
  have h := hb 1 (mem_boundary.mpr (by simp))
  obtain ⟨hr, h0⟩ := reference_zero hk (Tᴴ * T) (J 1) h.hermitian hz
  have hh := integral_mono (dualPoint_integrable hk hz (Tᴴ * T) hj)
    ((hi.const_mul (‖T‖^2 / c)).add (hr.const_mul (2 : ℝ)))
    (fun x => dualPoint_positive_bound hc T (hb _ (mem_boundary.mpr (cayley_norm hk x))) _ _)
  simp only [Pi.add_apply] at hh
  rw [integral_add (hi.const_mul (‖T‖^2 / c)) (hr.const_mul (2 : ℝ)), integral_const_mul,
    integral_const_mul, h0, mul_zero, add_zero] at hh
  exact div_le_div_of_nonneg_right hh (by positivity)

theorem Tester.wires_sq {P : List Port} {G : Register} (t : Tester P G) :
    ‖t.wires‖^2 = (outputDim P : ℝ) := by
  apply Complex.ofReal_injective
  rw [← frob_trace, trace_mul_comm, Complex.ofReal_natCast]
  exact t.trace_F

theorem strict_finite {P : List Port} (hk : 0 < κ) (hc : 0 < c)
    {J : ℂ → Sq P ℂ} (hj : ContinuousOn J boundary)
    (hb : ∀ z ∈ boundary, Dominates (J z) c)
    (hi : Integrable (fun x => ‖J (cayley κ x) - J 1‖^2)) :
    ∃ C : ℝ, ∀ F ∈ testers P, C ∈ upperBounds (dualValues κ F J) := by
  refine ⟨((outputDim P : ℝ) / c) * (∫ x, ‖J (cayley κ x) - J 1‖^2) / (2 * π), ?_⟩
  rintro _ ⟨_, t, rfl⟩ _ ⟨Z, hz, rfl⟩
  simpa only [Tester.F, t.wires_sq] using score_positive_bound hk hc t.wires hj hb hi hz

end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.score_positive_bound
#print axioms QuantumLearning.CombFactor.strict_finite

