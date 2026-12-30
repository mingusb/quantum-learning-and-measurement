import PaperAuditFifthSine

/-!
# The one-fifth visibility bound
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {T v : ℝ}

theorem sin_factor_nonneg (ht : 0 < T) (ht' : T ≤ 1)
    (hv : 0 < v) (hv' : v ≤ 1) :
    0 ≤ 1467/2000 * T * v * (1 - sine_loss v * T^2) := by
  have hs : 0 ≤ sine_loss v := by unfold sine_loss; positivity
  have h : sine_loss v ≤ 1 := by
    unfold sine_loss
    linarith only [pow_le_one₀ hv.le hv' (n := 2)]
  exact mul_nonneg (by positivity)
    (sub_nonneg.mpr ((mul_le_of_le_one_right hs (pow_le_one₀ ht.le ht')).trans h))

theorem vis_bound (ht : 0 < T) (ht' : T ≤ 1) (hv : 7/23 ≤ v) (hv' : v ≤ 1) :
    T/5 ≤ Real.sin (price T * v / 2) *
      Real.exp (-(penalty v - rebate v * T^2)) := by
  have h₀ : 0 < v := by linarith
  have h₁ := sin_factor_nonneg ht ht' h₀ hv'
  have h₂ := sin_lower ht ht' h₀
  have h₃ : 0 ≤ rebate v := by
    have hb := penalty_nonneg hv
    unfold rebate
    positivity
  have h₄ : 1 + rebate v * T^2 ≤ Real.exp (rebate v * T^2) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have h₅ := mul_le_mul (exp_lower h₀) h₄ (by positivity) (Real.exp_pos _).le
  have h₆ := mul_le_mul h₂ h₅ (by positivity) (h₁.trans h₂)
  rw [← Real.exp_add, show -penalty v + rebate v * T^2 =
    -(penalty v - rebate v * T^2) by ring] at h₆
  apply le_trans _ h₆
  have hm := mul_le_mul_of_nonneg_left
    (chord hv hv' (sq_nonneg T) (pow_le_one₀ ht.le ht')) ht.le
  unfold envelope at hm
  linarith only [hm]

#print axioms sin_factor_nonneg
#print axioms vis_bound
end QuantumLearning.Fifth
