import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absolute Taylor bounds for two-point interpolation

The even and odd tails are bounded separately by geometric series
with ratio u².  The factor of two in the final error pays for both
occurrences of the perturbed linear coefficient.
-/

noncomputable section
namespace QuantumLearning.WordBinary

variable {u : ℝ} {z d : ℂ}

private theorem majorant (k i : ℕ) (hz : ‖z‖ ≤ u) :
    ‖z ^ (2 * i + k) / ((2 * i + k).factorial : ℂ)‖ ≤
      ‖z‖ ^ k / (k.factorial : ℝ) * (u ^ 2) ^ i := by
  rw [norm_div, norm_pow, Complex.norm_natCast, pow_add, pow_mul, mul_comm,
    div_mul_eq_mul_div]
  refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (by positivity) ?_
  · exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hz 2) _
  · exact Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_left k _))

theorem cosh_tail (hz : ‖z‖ ≤ u) (hu : u < 1) :
    ‖Complex.cosh z - 1‖ ≤ ‖z‖ ^ 2 / 2 * (1 - u ^ 2)⁻¹ := by
  have hs := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_cosh z)
  simp only [Finset.sum_range_one, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one] at hs
  have hu' := (norm_nonneg _).trans hz
  have hg := hasSum_geometric_of_lt_one (sq_nonneg u) (pow_lt_one₀ hu' hu (by decide : 2 ≠ 0))
  apply hs.norm_le_of_bounded (hg.mul_left (‖z‖ ^ 2 / 2))
  intro i
  rw [Nat.mul_add, Nat.mul_one]
  simpa only [show (2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat] using majorant 2 i hz

theorem sinh_tail (hz : ‖z‖ ≤ u) (hu : u < 1) :
    ‖Complex.sinh z - z‖ ≤ ‖z‖ ^ 3 / 6 * (1 - u ^ 2)⁻¹ := by
  have hs := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_sinh z)
  simp only [Finset.sum_range_one, mul_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one,
    div_one] at hs
  have hu' := (norm_nonneg _).trans hz
  have hg := hasSum_geometric_of_lt_one (sq_nonneg u) (pow_lt_one₀ hu' hu (by decide : 2 ≠ 0))
  apply hs.norm_le_of_bounded (hg.mul_left (‖z‖ ^ 3 / 6))
  intro i
  rw [show 2 * (i + 1) + 1 = 2 * i + 3 by omega]
  simpa only [show (3 : ℕ).factorial = 6 by decide, Nat.cast_ofNat] using majorant 3 i hz

/-- The removable value at d = 0 is included. -/
def B (u : ℝ) (d : ℂ) : ℂ := if d = 0 then u else Complex.sinh (u * d) / d

theorem B_mul (u : ℝ) (d : ℂ) : B u d * d = Complex.sinh (u * d) := by
  by_cases h : d = 0
  · simp [h]
  · rw [B, ite_eq_right h, div_mul_cancel₀ _ h]

theorem norm_arg (hu : 0 ≤ u) (d : ℂ) : ‖(u : ℂ) * d‖ = u * ‖d‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]

theorem B_tail (hd : ‖d‖ ≤ 1) (hu : 0 ≤ u) (hu' : u < 1) :
    ‖B u d - u‖ ≤ u ^ 3 * ‖d‖ ^ 2 / 6 * (1 - u ^ 2)⁻¹ := by
  by_cases h : d = 0
  · simp [B, h]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  rw [← norm_mul, sub_mul, B_mul]
  have he := sinh_tail ((norm_arg hu d).trans_le (mul_le_of_le_one_right hu hd)) hu'
  rw [norm_arg hu d] at he
  exact he.trans_eq (by ring)

theorem series_error (hd : ‖d‖ ≤ 1) (hu : 0 ≤ u) (hu' : u < 1) :
    ‖Complex.cosh (u * d) - 1‖ + 2 * ‖B u d - u‖ ≤
      u ^ 2 * ‖d‖ ^ 2 / (2 * (1 - u)) := by
  have he := cosh_tail ((norm_arg hu d).trans_le (mul_le_of_le_one_right hu hd)) hu'
  rw [norm_arg hu d] at he
  apply (add_le_add he (mul_le_mul_of_nonneg_left (B_tail hd hu hu') (by norm_num : (0:ℝ) ≤ 2))).trans
  have hv : 0 < 1 - u := sub_pos.mpr hu'
  rw [show 1 - u ^ 2 = (1 - u) * (1 + u) by ring]
  field_simp
  linarith only [show 0 ≤ u ^ 3 * ‖d‖ ^ 2 by positivity]

#print axioms cosh_tail
#print axioms sinh_tail
#print axioms B_mul
#print axioms B_tail
#print axioms series_error

end QuantumLearning.WordBinary
