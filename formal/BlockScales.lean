import BlockJacobian

/-!
# Explicit constants in the statistical lower bound

The cube has half-width 1/(16√d), where d is the matrix dimension. This
ensures a fixed lower bound on the Jacobian independently of d. A much
narrower clipping width controls the boundary flux.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Lower

def radius (n : ℝ) := 1 / (16 * Real.sqrt n)

def width (β n : ℝ) := β / (256 * Real.sqrt n)

def factor (β n : ℝ) := β ^ 3 / (32 * n)

theorem radius_pos {n : ℝ} (hn : 0 < n) : 0 < radius n := by unfold radius; positivity

theorem width_pos {β n : ℝ} (hb : 0 < β) (hn : 0 < n) : 0 < width β n := by
  unfold width
  positivity

theorem boundary (β n : ℝ) : 2 * width β n = β / 8 * radius n := by
  unfold width radius
  ring

theorem radius_sq {n : ℝ} (hn : 0 < n) : n ^ 2 * radius n ^ 2 = n / 256 := by
  rw [radius, div_pow, mul_pow, Real.sq_sqrt hn.le]
  field_simp
  ring

theorem width_sq {n : ℝ} (hn : 0 < n) (β : ℝ) :
    n ^ 2 * width β n ^ 2 = n * β ^ 2 / 65536 := by
  rw [width, div_pow, mul_pow, Real.sq_sqrt hn.le]
  field_simp
  ring

theorem young_constant {n β : ℝ} (hn : 0 < n) (hb : 0 < β) {s L : ℝ}
    (hi : L ≤ n ^ 3 / β ^ 2)
    (hs : -(β ^ 2 * (n ^ 2 * (2 * width β n) ^ 2) + 2 * factor β n ^ 2 * L) ≤
      2 * factor β n * s) : -(β * n ^ 2 / 16) ≤ s := by
  have hf : 0 < factor β n := by unfold factor; positivity
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0 : ℝ) < 2) hf)
  apply le_trans _ hs
  rw [mul_neg, neg_le_neg_iff]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi
    (by positivity : 0 ≤ 2 * factor β n ^ 2))) ?_
  have hw : n ^ 2 * (2 * width β n) ^ 2 = n * β ^ 2 / 16384 := by
    rw [mul_pow]
    linarith only [width_sq hn β]
  rw [hw, factor]
  field_simp
  norm_num

variable {d κ : Type*} [Fintype d] [DecidableEq d] [Fintype κ] [DecidableEq κ]

theorem cube_size [Nonempty d] (q : Coordinates d κ) (x : κ → ℝ)
    (h : ∀ i, |x i| ≤ radius (Fintype.card d)) :
    ∑ i, x i ^ 2 ≤ (Fintype.card d : ℝ) / 256 := by
  have h₀ (i : κ) : x i ^ 2 ≤ radius (Fintype.card d) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
  have h₁ := sum_le_sum (s := univ) fun i _ => h₀ i
  rw [sum_const, card_univ, nsmul_eq_mul, card_real q, radius_sq (by positivity)] at h₁
  exact h₁

end Lower

#print axioms Lower.young_constant
#print axioms Lower.cube_size

end QuantumLearning.Block

