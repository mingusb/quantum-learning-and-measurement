import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Constants and homogeneity in the product induction
-/

noncomputable section
namespace QuantumLearning.ProductTest

def loss (n : ℕ) := (2 * Real.exp 1)^(n*n)

theorem loss_nonneg (n : ℕ) : 0 ≤ loss n := by unfold loss; positivity

theorem loss_two {c r : ℝ} (hr : 0 ≤ r) (h : r ≤ Real.exp 1 * c) :
    r^2 ≤ loss 2 * c^2 := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  refine (pow_le_pow_left₀ hr h 2).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold loss
  exact (pow_le_pow_left₀ (by positivity : 0 ≤ Real.exp 1)
    (show Real.exp 1 ≤ 2 * Real.exp 1 by linarith) 2).trans
    (pow_le_pow_right₀ (by linarith) (by decide))

theorem loss_step (n : ℕ) :
    (4 * Real.exp 1)^n * loss n ≤ loss (n+1) := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have h : 4 * Real.exp 1 ≤ (2 * Real.exp 1)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left he (Real.exp_pos 1).le]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h n)
    (loss_nonneg n)).trans ?_
  unfold loss
  rw [← pow_mul, ← pow_add]
  apply pow_le_pow_right₀ (by linarith)
  nlinarith

theorem gain {n : ℕ} {r b : ℝ} (hn : 1 ≤ n) (hr : 0 ≤ r) (hb : 0 ≤ b) :
    r^(n+1) * b^n ≤ (r * (r+b))^n * b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have h : r * b^n ≤ (r+b)^(n+1) := by
    rw [pow_succ, mul_comm r]
    exact mul_le_mul (pow_le_pow_left₀ hb (by linarith) _) (by linarith) hr (by positivity)
  rw [mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (show 0 ≤ r^(n+1) by positivity)) hb)
  exact le_of_eq (by simp only [Nat.succ_eq_add_one]; ring)

theorem induction_step {n : ℕ} {r b k c : ℝ}
    (hn : 1 ≤ n) (hr : 0 < r) (hb : 0 < b)
    (h : r * (r + b^2) ≤ 4 * Real.exp 1 * k)
    (ih : ((b⁻¹)^2 * k)^n ≤ loss n * (b⁻¹ * c)^2) :
    r^(n+1) ≤ loss (n+1) * c^2 := by
  have hh : k^n * b^2 ≤ loss n * c^2 * (b^2)^n := by
    rw [mul_pow, mul_pow, inv_pow, inv_pow] at ih
    field_simp at ih
    linarith only [ih]
  apply le_of_mul_le_mul_right _ (show 0 < (b^2)^n by positivity)
  calc
    _ ≤ (r * (r+b^2))^n * b^2 := gain hn hr.le (sq_nonneg _)
    _ ≤ (4 * Real.exp 1 * k)^n * b^2 := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h n) (sq_nonneg _)
    _ = (4 * Real.exp 1)^n * (k^n * b^2) := by rw [mul_pow, mul_assoc]
    _ ≤ (4 * Real.exp 1)^n * (loss n * c^2 * (b^2)^n) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = ((4 * Real.exp 1)^n * loss n) * c^2 * (b^2)^n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (loss_step n) (sq_nonneg _)) (by positivity)

#print axioms induction_step

end QuantumLearning.ProductTest
