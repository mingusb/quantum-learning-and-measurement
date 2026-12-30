import ListExact

/-! # Scaling the response when the weighted optimizer is approximate
The phase readout is reduced by α. The cubic loss is no larger
than α times the loss in the exact search.
-/

noncomputable section
namespace QuantumLearning.FifthSearch

open Set Matrix _root_.Phase WordBinary WordFamily WordSelection Fifth
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


variable {T v α : ℝ}

theorem small_sine (ht : 0 < T) (ht' : T ≤ 1) (hv : 0 < v)
    (hα : 0 < α) (h₁ : α ≤ 1) :
    α * (1467/2000 * T * v * (1 - sine_loss v * T^2)) ≤
      Real.sin (price T * (α*v) / 2) := by
  refine le_trans ?_ (sin_lower ht ht' (mul_pos hα hv))
  have h : sine_loss (α*v) ≤ sine_loss v := by
    have hq := pow_le_pow_left₀ (mul_pos hα hv).le (mul_le_of_le_one_left hv.le h₁) 2
    unfold sine_loss
    linarith
  have hm := mul_le_mul_of_nonneg_left h
    (show (0:ℝ) ≤ α*T*v*T^2 by positivity)
  linarith only [hm]

theorem reduced_visibility (ht : 0 < T) (ht' : T ≤ 1) (hv : 7/23 ≤ v) (hv' : v ≤ 1)
    (hα : 0 < α) (h₁ : α ≤ 1) :
    α*T/5 ≤ Real.sin (price T * (α*v) / 2) *
      Real.exp (-(penalty v - rebate v * T^2)) := by
  have h₀ : 0 < v := by linarith
  have h₃ : 0 ≤ rebate v := by
    have hb := penalty_nonneg hv
    unfold rebate
    positivity
  have h₄ : 1 + rebate v * T^2 ≤ Real.exp (rebate v * T^2) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have h₅ := mul_le_mul (exp_lower h₀) h₄ (by positivity) (Real.exp_pos _).le
  have hs := small_sine ht ht' h₀ hα h₁
  have h₆ := mul_le_mul hs h₅ (by positivity)
    ((mul_nonneg hα.le (sin_factor_nonneg ht ht' h₀ hv')).trans hs)
  rw [← Real.exp_add, show -penalty v + rebate v * T^2 =
    -(penalty v - rebate v * T^2) by ring] at h₆
  apply le_trans _ h₆
  have hm := mul_le_mul_of_nonneg_left
    (chord hv hv' (sq_nonneg T) (pow_le_one₀ ht.le ht')) (mul_pos hα ht).le
  unfold envelope at hm
  linarith only [hm]

end QuantumLearning.FifthSearch

#print axioms QuantumLearning.FifthSearch.small_sine
#print axioms QuantumLearning.FifthSearch.reduced_visibility
