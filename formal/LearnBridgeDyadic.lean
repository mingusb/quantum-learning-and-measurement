import LearnBridgeLevelCost

/-!
# First-separation summation on the complete time cube
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control.Mesh

variable {n m k : ℕ} {T h : ℝ}

variable {C U : ℝ} {F : (Fin n → ℝ) → ℝ}

def timeCube (T : ℝ) (n : ℕ) : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Set.Ico 0 T)

theorem first_box (T : ℝ) (n : ℕ) : timeCube T n = box T (0 : Cells n 1) := by
  simp [timeCube, box, cell, step]

theorem first_residual (hT : 0 < T) (hC : 0 ≤ C) (hF : ∀ x, 0 ≤ F x)
    (h : ∀ r, Function.Injective r → mass T F 1 r ≤ C * step T 1^(n-1)) :
    (∫ x in timeCube T n, F x) ≤ C * T^(n-1) + residual (mass T F 1) := by
  rw [first_box, ← sum_unresolved]
  have hh := unresolved_local (mul_nonneg hC (pow_nonneg (step_pos hT zero_lt_one).le _))
    h (0 : Cells n 1)
  have ht := single_le_sum (f := unresolved (mass T F 1))
    (fun i _ => unresolved_nonneg (mass_nonneg hF _ _) i) (mem_univ 0)
  simp only [step, Nat.cast_one, div_one] at hh
  exact hh.trans (add_le_add_right ht _)

theorem levels (hn : 1 ≤ n) (hT : 0 < T) (hC : 0 ≤ C)
    (hf : Measurable F) (hF : ∀ x, 0 ≤ F x) (hU : ∀ x, F x ≤ U)
    (h : ∀ j : ℕ, ∀ r, Function.Injective r →
      mass T F (2^j) r ≤ C * step T (2^j)^(n-1)) (k : ℕ) :
    (∫ x in timeCube T n, F x) ≤
      (1+2*(n.choose 2 : ℝ)*k) * C * T^(n-1) + residual (mass T F (2^k)) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero, one_mul]
    exact first_residual hT hC hF (h 0)
  | succ k ih =>
    have hh := h (k+1)
    rw [pow_succ'] at hh
    have hu := level_step hn hT hC hf hF hU (by positivity : 0 < 2^k) hh
    rw [pow_succ', Nat.cast_add, Nat.cast_one]
    exact (ih.trans (add_le_add_right hu _)).trans_eq (by ring)

theorem dyadic_bound (hn : 1 ≤ n) (hT : 0 < T) (hC : 0 ≤ C)
    (hf : Measurable F) (hF : ∀ x, 0 ≤ F x) (hU : ∀ x, F x ≤ U)
    (h : ∀ j : ℕ, ∀ r, Function.Injective r →
      mass T F (2^j) r ≤ C * step T (2^j)^(n-1)) (k : ℕ) :
    (∫ x in timeCube T n, F x) ≤
      (1+2*(n.choose 2 : ℝ)*k) * C * T^(n-1) +
      (n.choose 2 : ℝ) * U * T^n / 2^k := by
  have hu := level_tail hn hT hF hU (by positivity : 0 < 2^k)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hu
  exact (levels hn hT hC hf hF hU h k).trans (add_le_add_right hu _)

#print axioms levels
#print axioms dyadic_bound

end QuantumLearning.Control.Mesh
