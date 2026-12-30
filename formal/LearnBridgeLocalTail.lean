import LearnBridgePropagation

/-!
# Sharp second and higher order local remainders
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Series

variable {R S x : ℝ} {m n k : ℕ}
  {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  {u v : ℕ → A}

def tail (R : ℝ) (k : ℕ) := ∑' j : ℕ, bound R (j+k)

theorem bound_sum (R : ℝ) : HasSum (bound R) (Real.exp R) := by
  rw [show bound R = majorant 1 R by funext n; simp [bound,majorant]]
  simpa using majorant_sum 1 R

theorem tail_summable (R : ℝ) (k : ℕ) : Summable fun j : ℕ => bound R (j+k) :=
  (summable_nat_add_iff _).mpr (bound_sum R).summable

theorem tail_nonneg (hR : 0 ≤ R) (k : ℕ) : 0 ≤ tail R k :=
  tsum_nonneg fun _ => bound_nonneg hR _

theorem tail_growth (hR : 0 ≤ R) (k : ℕ) : tail R k ≤ R^k * Real.exp R := by
  rw [← (majorant_sum (R^k) R).tsum_eq]
  refine (tail_summable R k).tsum_le_tsum (fun j => ?_) (majorant_sum _ _).summable
  rw [bound, majorant, ← mul_div_assoc, pow_add, mul_comm (R^j)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast Nat.factorial_le (Nat.le_add_right j k))

omit [NormedAlgebra ℂ A] in
theorem Controlled.truncated (h : Controlled u R) (k : ℕ) :
    ‖∑' j : ℕ, u (j+k)‖ ≤ tail R k := by
  have hs : Summable fun j => ‖u (j+k)‖ :=
    (tail_summable R k).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => h _)
  exact (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (fun _ => h _) (tail_summable R k))

variable [CompleteSpace A]

theorem Controlled.at_one (h : Controlled u R) (k : ℕ) :
    ‖value u 1 - ∑ j ∈ range k, u j‖ ≤ tail R k := by
  have hs := (bound_sum R).summable.of_norm_bounded (f := u) h
  simp only [value, Complex.ofReal_one, one_pow, one_smul]
  rw [← hs.sum_add_tsum_nat_add k, add_sub_cancel_left]
  exact h.truncated _

theorem Controlled.first_order (h : Controlled u R) :
    ‖value u 1 - (u 0 + u 1)‖ ≤ tail R 2 := by
  simpa [sum_range_succ] using h.at_one 2

#print axioms tail_growth
#print axioms Controlled.first_order

end QuantumLearning.Control.Series
