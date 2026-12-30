import PaperAuditFifthSeries

/-!
# A Gaussian bound for the interpolation factor
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset WordBinary

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {u : ℝ} {c d : ℂ}

theorem coefficient_bound (hu : 0 < u) (d : ℂ) :
    ∃ t : ℂ, B u d = u * t ∧
      ‖t‖ + ‖Complex.cosh (u * d) - t‖ ≤ Real.cosh ‖(u : ℂ) * d‖ := by
  by_cases h : d = 0
  · exact ⟨1, by simp [h, B], by simp [h]⟩
  have he : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  refine ⟨B u d / (u : ℂ), (mul_div_cancel₀ _ he).symm, coupled (mul_ne_zero he h) ?_⟩
  rw [mul_comm _ d, mul_assoc, mul_div_cancel₀ _ he, mul_comm, B_mul, mul_comm _ d]

theorem base_one (h : Pair c d) (hu : 0 ≤ u) :
    1 ≤ ‖1 - (u : ℂ) * c‖ + u := by
  have h₁ := norm_sub_norm_le (1 : ℂ) (u * c)
  rw [norm_one, norm_mul, Complex.norm_of_nonneg hu] at h₁
  linarith only [h₁, mul_le_of_le_one_right hu h.center]

theorem factor (h : Pair c d) (hu : 0 < u) :
    N u c d ≤ (‖1 - (u : ℂ) * c‖ + u) * Real.exp ((u * ‖d‖)^2 / 2) := by
  obtain ⟨t,ht,he⟩ := coefficient_bound hu d
  rw [norm_arg hu.le] at he
  have ha : A u c d = (1 - (u : ℂ) * c) * t + (Complex.cosh (u * d) - t) := by
    rw [A,ht]
    ring
  have ho := base_one h hu.le
  have hm := mul_le_mul_of_nonneg_left (he.trans (Real.cosh_le_exp_half_sq _))
    (zero_le_one.trans ho)
  apply le_trans _ hm
  rw [N, ha, ht, norm_mul, Complex.norm_of_nonneg hu.le]
  have hs := norm_add_le ((1 - (u : ℂ) * c) * t) (Complex.cosh (u * d) - t)
  rw [norm_mul] at hs
  linarith only [hs, mul_le_mul_of_nonneg_right ho (norm_nonneg (Complex.cosh (u * d) - t))]

#print axioms coefficient_bound
#print axioms base_one
#print axioms factor
end QuantumLearning.Fifth
