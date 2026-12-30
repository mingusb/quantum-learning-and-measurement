import LearnBridgeConvolution

/-!
# The first nonzero degree in a composed instrument
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Series

variable {R S x : ℝ} {m n k : ℕ}
  {A : Type*} [NormedRing A]
  {u v : ℕ → A}

def Begins (u : ℕ → A) (k : ℕ) := ∀ n < k, u n = 0

theorem Begins.convolve (hu : Begins u m) (hv : Begins v n) :
    Begins (convolve u v) (m+n) := by
  intro k hk
  unfold Series.convolve
  apply sum_eq_zero
  intro i hi'
  have hi₀ := mem_range.mp hi'
  by_cases hi : i < m
  · rw [hu i hi, zero_mul]
  rw [hv _ (by omega : k-i < n), mul_zero]

theorem leading_product (hu : Begins u m) (hv : Begins v n) :
    convolve u v (m+n) = u m * v n := by
  rw [convolve, sum_eq_single_of_mem m (mem_range.mpr (by omega)), Nat.add_sub_cancel_left]
  intro i hi' hi
  have hi₀ := mem_range.mp hi'
  rcases lt_or_gt_of_ne hi with h | h
  · rw [hu i h, zero_mul]
  rw [hv _ (by omega : m+n-i < n), mul_zero]

theorem convolve_zero (u v : ℕ → A) : convolve u v 0 = u 0 * v 0 := by
  simp [convolve]

theorem convolve_one (u v : ℕ → A) : convolve u v 1 = u 0 * v 1 + u 1 * v 0 := by
  rw [convolve, sum_range_succ, sum_range_one]

def constant (c : A) (n : ℕ) := if n = 0 then c else 0

theorem controlled_constant {c : A} (hc : ‖c‖ ≤ 1) : Controlled (constant c) 0 := by
  intro n
  cases n with
  | zero => simpa [constant, bound] using hc
  | succ n => simp [constant, bound]

theorem value_constant [NormedAlgebra ℂ A] (x : ℝ) (c : A) :
    value (constant c) x = c := by
  unfold value
  rw [tsum_eq_single 0]
  · simp [constant]
  intro i hi
  simp [constant, hi]

#print axioms Begins.convolve
#print axioms leading_product

end QuantumLearning.Control.Series
