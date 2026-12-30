import EchoRepeatPhase

/-!
# Choosing one bounded test at the fluctuation scale
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory



theorem centered_scale {d : ℝ} {n : ℕ} (hd : 0 ≤ d) (hn : 1 ≤ n) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ n*t^2 ≤ (1:ℝ)/16 ∧
      4*n*d*t = min 1 (Real.sqrt n * d) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  let w := Real.sqrt (n:ℝ)
  have hw : 1 ≤ w := Real.one_le_sqrt.mpr hn1
  have hw0 : 0 < w := by linarith
  have he : w^2=n := Real.sq_sqrt hn0.le
  by_cases h : w*d ≤ 1
  · refine ⟨1/(4*w),by positivity,?_,?_,?_⟩
    · rw [div_le_iff₀ (by positivity)]
      linarith
    · rw [div_pow,← mul_div_assoc]
      field_simp
      nlinarith
    rw [min_eq_right h,← he]
    field_simp
  have hd0 : 0 < d := lt_of_le_of_ne hd (by rintro h'; subst d; simp at h)
  refine ⟨1/(4*(n:ℝ)*d),by positivity,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [show w ≤ (n:ℝ) by nlinarith, mul_le_mul_of_nonneg_right
      (show w ≤ (n:ℝ) by nlinarith) hd]
  · rw [div_pow,← mul_div_assoc]
    field_simp
    have hi : 1 ≤ (n:ℝ)*d^2 := by
      rw [← he,← mul_pow]
      nlinarith
    nlinarith
  rw [min_eq_left (le_of_not_ge h)]
  field_simp

theorem char_lift {z w : ℂ} {d t : ℝ} {n : ℕ} (hd : 0 ≤ d)
    (ht : 0 ≤ t) (h1 : (n:ℝ)*t^2 ≤ 1/16)
    (hf : 4*n*d*t = min 1 (Real.sqrt n * d))
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hm : 1-t^2 ≤ ‖w‖)
    (he : ‖z-w‖ = 2*t*d) :
    min 1 (Real.sqrt n * d) / 5 ≤ ‖z^n-w^n‖ := by
  have had := one_add_mul_le_pow (a := ‖w‖-1) (by linarith [norm_nonneg w]) (n-1)
  rw [add_sub_cancel] at had
  have ha : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hpow : 15/16 ≤ ‖w‖^(n-1) := by
    nlinarith only [had,h1,mul_le_mul_of_nonneg_right ha (sq_nonneg t),
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) (n-1))]
  have hh : (n:ℝ)*‖z-w‖ ≤ 1/2 := by
    rw [he]
    nlinarith only [hf,min_le_left (1:ℝ) (Real.sqrt n*d)]
  apply le_trans _ (phase_carry hz hw hpow hh)
  rw [he,← hf]
  nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) ht) hd]

end Phase.UnitaryMemory

#print axioms Phase.UnitaryMemory.centered_scale
#print axioms Phase.UnitaryMemory.char_lift

