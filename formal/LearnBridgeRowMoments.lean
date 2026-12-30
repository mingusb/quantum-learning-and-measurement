import LearnBridgeRows
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The exponential moment of the number of private levels

The elementary falling-subword bound sums against the square of an
exponential series. Convexity then gives the full estimate for every
parameter between zero and one.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open Real

private theorem row_term (t q : ℕ) :
    Real.exp q * ((t.choose q : ℝ) / q.factorial) ≤
      ((2 * Real.sqrt t) ^ q / q.factorial) ^ 2 := by
  have hq : (0 : ℝ) < q.factorial := by positivity
  have hnat : q.factorial * t.choose q ≤ t ^ q := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have ha : (q.factorial : ℝ) * t.choose q ≤ (t : ℝ) ^ q := by exact_mod_cast hnat
  have he : Real.exp q ≤ (4 : ℝ) ^ q := by
    rw [← mul_one (q : ℝ), Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_three.le.trans (by norm_num)) _
  have hb := mul_le_mul he ha (by positivity) (by positivity)
  calc
    _ = Real.exp q * ((q.factorial : ℝ) * t.choose q) / (q.factorial : ℝ) ^ 2 := by
      field_simp
    _ ≤ (4 : ℝ) ^ q * t ^ q / (q.factorial : ℝ) ^ 2 := by gcongr
    _ = _ := by
      rw [div_pow, pow_right_comm, mul_pow, Real.sq_sqrt (by positivity), ← mul_pow]
      norm_num

theorem row_exp {t : ℕ} {m : ℕ → ℝ}
    (hb : ∀ i ∈ range t, m i ≤ (t.choose (i + 1) : ℝ) / (i + 1).factorial) :
    ∑ i ∈ range t, Real.exp ((i + 1 : ℕ) : ℝ) * m i ≤ Real.exp (4 * Real.sqrt t) := by
  let f := fun i : ℕ => (2 * Real.sqrt t) ^ i / i.factorial
  have hp (i : ℕ) : 0 ≤ f i := by unfold f; positivity
  calc
    _ ≤ ∑ i ∈ range t, f (i + 1) ^ 2 := by
      apply sum_le_sum
      intro i hi
      exact (mul_le_mul_of_nonneg_left (hb i hi) (Real.exp_pos _).le).trans (row_term _ _)
    _ ≤ ∑ i ∈ range (t + 1), f i ^ 2 := by
      rw [sum_range_succ']
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ (∑ i ∈ range (t + 1), f i) ^ 2 :=
      sum_sq_le_sq_sum_of_nonneg (fun i _ => hp i)
    _ ≤ Real.exp (2 * Real.sqrt t) ^ 2 := by
      exact pow_le_pow_left₀ (sum_nonneg fun i _ => hp i)
        (Real.sum_le_exp_of_nonneg (by positivity) _) _
    _ = _ := by rw [sq, ← Real.exp_add]; congr 1; ring

theorem row_mgf {t : ℕ} {m : ℕ → ℝ}
    (hm : ∀ i ∈ range t, 0 ≤ m i) (hs : ∑ i ∈ range t, m i = 1)
    (hb : ∀ i ∈ range t, m i ≤ (t.choose (i + 1) : ℝ) / (i + 1).factorial)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∑ i ∈ range t, Real.exp (a * ((i + 1 : ℕ) : ℝ)) * m i ≤
      Real.exp (a * (4 * Real.sqrt t)) := by
  let C := 4 * Real.sqrt t
  have h₁ (x : ℝ) : Real.exp (a * x - a * C) ≤ 1 - a + a * (Real.exp x / Real.exp C) := by
    have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (x - C))
      (sub_nonneg.mpr ha') ha (sub_add_cancel _ _)
    simpa only [smul_eq_mul, mul_zero, zero_add, mul_sub, Real.exp_zero, mul_one, Real.exp_sub x C]
      using hc
  have h₂ : ∑ i ∈ range t, Real.exp (a * ((i + 1 : ℕ) : ℝ) - a * C) * m i ≤ 1 := by
    apply (sum_le_sum (s := range t) (fun i hi =>
      mul_le_mul_of_nonneg_right (h₁ ((i + 1 : ℕ) : ℝ)) (hm i hi))).trans
    simp only [add_mul, sum_add_distrib, ← Finset.mul_sum, hs, mul_one, mul_assoc,
      div_mul_eq_mul_div, ← sum_div]
    have hh := div_le_one_of_le₀ (row_exp hb) (Real.exp_pos C).le
    nlinarith only [hh, ha]
  simp only [Real.exp_sub, div_mul_eq_mul_div, ← sum_div, div_le_iff₀ (Real.exp_pos _),
    one_mul] at h₂
  exact h₂

#print axioms row_exp
#print axioms row_mgf

end QuantumLearning.Block.Learn
