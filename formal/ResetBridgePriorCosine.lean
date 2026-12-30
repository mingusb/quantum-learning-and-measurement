import ResetBridgeFiniteJointIntegral
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}

open Real

def wave (h t : ℝ) := cos (π / (2*h) * t) / √h
def slope (h t : ℝ) := -sin (π / (2*h) * t) * (π / (2*h)) / √h

theorem wave_deriv (h t : ℝ) : HasDerivAt (wave h) (slope h t) t := by
  unfold wave slope
  simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (π / (2*h))).cos.div_const (√h))

theorem wave_smooth (h : ℝ) : ContDiff ℝ 1 (wave h) := by
  unfold wave
  fun_prop

theorem slope_cont (h : ℝ) : Continuous (slope h) := by
  unfold slope
  fun_prop

theorem wave_even (h t : ℝ) : wave h (-t) = wave h t := by
  simp [wave]

private theorem endpoint (hh : 0 < h) : π / (2*h) * h = π / 2 := by
  field_simp

theorem wave_zero (hh : 0 < h) : wave h h = 0 := by
  simp [wave,endpoint hh]

theorem wave_integral (hh : 0 < h) :
    ∫ t in Icc (-h) h, wave h t ^ 2 = 1 := by
  simp only [wave, div_pow, sq_sqrt hh.le]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hh.le),
    intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left
      (fun t => cos t ^ 2) (by positivity : π/(2*h) ≠ 0), integral_cos_sq]
  simp only [mul_neg,endpoint hh,cos_neg,cos_pi_div_two,zero_mul,smul_eq_mul]
  field_simp
  ring

theorem slope_integral (hh : 0 < h) :
    ∫ t in Icc (-h) h, slope h t ^ 2 = π^2/(4*h^2) := by
  simp only [slope, div_pow, mul_pow, neg_sq, sq_sqrt hh.le]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hh.le),
    intervalIntegral.integral_div, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_mul_left
      (fun t => sin t ^ 2) (by positivity : π/(2*h) ≠ 0), integral_sin_sq]
  simp only [mul_neg,endpoint hh,cos_neg,cos_pi_div_two,mul_zero,smul_eq_mul]
  field_simp
  ring

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.wave_deriv
#print axioms QuantumLearning.Reset.CosinePrior.wave_integral
#print axioms QuantumLearning.Reset.CosinePrior.slope_integral
