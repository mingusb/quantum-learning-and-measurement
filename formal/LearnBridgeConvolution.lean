import LearnBridgeResponseLayers

/-!
# Absolutely convergent ordered products of operator-valued series
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Series

variable {R S x : ℝ} {m n k : ℕ}
  {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  {u v : ℕ → A}

def bound (R : ℝ) (n : ℕ) := R^n / (n.factorial : ℝ)

def Controlled (u : ℕ → A) (R : ℝ) := ∀ n, ‖u n‖ ≤ bound R n

def value (u : ℕ → A) (x : ℝ) := ∑' n, (x : ℂ)^n • u n

def convolve (u v : ℕ → A) (n : ℕ) := ∑ i ∈ range (n+1), u i * v (n-i)

theorem bound_nonneg (hR : 0 ≤ R) (n : ℕ) : 0 ≤ bound R n := by unfold bound; positivity

theorem bound_add (R S : ℝ) (n : ℕ) :
    bound (R+S) n = ∑ i ∈ range (n+1), bound R i * bound S (n-i) := by
  unfold bound
  rw [add_pow, sum_div]
  refine sum_congr rfl fun i hi => ?_
  have he := choose_div_factorial (Nat.lt_succ_iff.mp (mem_range.mp hi))
  linear_combination (R^i * S^(n-i)) * he

omit [NormedAlgebra ℂ A] in
theorem Controlled.convolve (hu : Controlled u R) (hv : Controlled v S) :
    Controlled (convolve u v) (R+S) := by
  intro n
  rw [bound_add]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  exact (norm_mul_le _ _).trans
    (mul_le_mul (hu i) (hv _) (norm_nonneg _) ((norm_nonneg _).trans (hu _)))

theorem Controlled.absolute (hu : Controlled u R) (hx : |x| ≤ 1) :
    Summable (fun n => ‖(x : ℂ)^n • u n‖) := by
  refine (majorant_sum 1 R).summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro n
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, majorant, one_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)).trans (hu n)

variable [CompleteSpace A]

theorem Controlled.hasSum (hu : Controlled u R) (hx : |x| ≤ 1) :
    HasSum (fun n => (x : ℂ)^n • u n) (value u x) :=
  (hu.absolute hx).of_norm.hasSum

theorem value_convolve (hu : Controlled u R) (hv : Controlled v S) (hx : |x| ≤ 1) :
    value (convolve u v) x = value u x * value v x := by
  unfold value
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hu.absolute hx) (hv.absolute hx)]
  refine tsum_congr fun n => ?_
  rw [convolve, Finset.smul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add,
    Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hi))]

#print axioms Controlled.convolve
#print axioms value_convolve

end QuantumLearning.Control.Series
