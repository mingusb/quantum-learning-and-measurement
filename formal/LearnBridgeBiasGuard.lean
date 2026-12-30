import LearnBridgeBiasRatio

/-!
# Bias control through both rejection rules including arbitrarily large errors
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Stationary
namespace Wick.Inverse
variable {a b c z y E O U V : ℂ}

theorem Small.unrejected (h : Small a c)
    (hh : ‖V - odd a c‖ + ‖U - even a c‖ ≤ 1/10) : Inverse.accepted U V := by
  have hn := norm_sub_norm_le (even a c) U
  rw [norm_sub_rev] at hn
  have hu : 1/2 ≤ ‖U‖ := by linarith [h.even_low,norm_nonneg (V - odd a c)]
  refine ⟨hu,?_⟩
  rw [norm_div,div_le_iff₀ (by linarith : 0 < ‖U‖)]
  linarith [norm_sub_norm_le V (odd a c),h.odd_bound,norm_nonneg (U - even a c)]

theorem rejected_scalar {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (h : 1/10 < x+y) :
    16*(x+t*y) ≤ 512*(x^2+x*y+t*y^2) := by
  nlinarith only [sq_nonneg x,mul_nonneg hx hy,mul_nonneg ht (sq_nonneg y),
    mul_le_mul_of_nonneg_right ht' (mul_nonneg hx hy),
    mul_le_mul_of_nonneg_right h.le (show 0 ≤ x+t*y by positivity)]

theorem Small.remainder (h : Small a c) (U V : ℂ) :
    ‖estimate U V - c - differential (even a c) (odd a c) (V-odd a c) (U-even a c)‖ ≤
      512*(‖V-odd a c‖^2+‖V-odd a c‖*‖U-even a c‖+‖odd a c‖*‖U-even a c‖^2) := by
  have ho : ‖odd a c‖ ≤ 1 := by linarith [h.odd_bound]
  by_cases hu : Inverse.accepted U V
  · have he := division_error h.accepted hu
    rw [h.identify] at he
    exact he.trans (remainder_scalar (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ho
      (norm_nonneg _) (robust_division hu.1 h.accepted.1 _ _))
  have hz : 1/10 < ‖V-odd a c‖+‖U-even a c‖ := lt_of_not_ge (fun hh => hu (h.unrejected hh))
  refine (norm_sub_le _ _).trans ((add_le_add (h.stable U V) (differential_bound h.accepted _ _)).trans ?_)
  rw [← add_mul,show (8:ℝ)+8=16 by norm_num]
  exact rejected_scalar (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ho hz

theorem Small.capped (h : Small a c) (U V : ℂ) :
    ‖estimate U V - c‖ ≤ 8*(‖V-odd a c‖+‖odd a c‖*min 1 ‖U-even a c‖) := by
  rcases le_total ‖U-even a c‖ 1 with he | he
  · rw [min_eq_right he]
    exact h.stable U V
  rw [min_eq_left he,mul_one]
  have hb : ‖estimate U V‖ ≤ 4*‖V‖ := by
    rw [estimate]
    split
    · rename_i h'
      have hh := artanh_diff h'.2 (show ‖(0:ℂ)‖ ≤ 1/2 by norm_num)
      rw [show artanh 0 = 0 by simp [artanh],sub_zero,sub_zero] at hh
      linarith [norm_over h'.1 V]
    simp
  linarith [norm_sub_le (estimate U V) c,h.odd_low,norm_sub_norm_le V (odd a c),
    norm_nonneg (V-odd a c),norm_nonneg (odd a c)]

#print axioms Small.remainder
#print axioms Small.capped

end Wick.Inverse
end QuantumLearning.Stationary
