import LearnBridgeProjAdd

/-!
# Power budget for the centered sum recurrence
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {p : ℕ}

variable {K : ℕ → ℝ} {x y : ℝ}

def momentCost (K : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => 2^(2*(n+1)) * (momentCost K n * K 1 + K (n+1))

theorem momentCost_nn (hK : ∀ j, 0 ≤ K j) (j : ℕ) : 0 ≤ momentCost K j := by
  induction j with
  | zero => exact zero_le_one
  | succ j ih =>
    rw [momentCost]
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg ih (hK _)) (hK _))

theorem cash (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ℕ) :
    x^j * y ≤ (x+y)^(j+1) - x^(j+1) := by
  rw [le_sub_iff_add_le',pow_succ,← mul_add,pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (le_add_of_nonneg_right hy) _)
    (add_nonneg hx hy)

theorem grow (hK : ∀ j, 0 ≤ K j) (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ℕ) :
    momentCost K (j+1) * x^(j+1) + 2^(2*(j+1)) *
      (momentCost K j * x^j * (K 1 * y) + K (j+1)*y^(j+1)) ≤
        momentCost K (j+1) * (x+y)^(j+1) := by
  rw [← le_sub_iff_add_le',← mul_sub,momentCost,mul_assoc _ (_+_),add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left (cash hx hy j)
      (mul_nonneg (momentCost_nn hK j) (hK _))
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr (subadd hx hy (by omega))) (hK _)

#print axioms grow

end Project
end Dark
end QuantumLearning.Stationary
