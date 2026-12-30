import LearnBridgeBarrierInverse

/-!
# The log-likelihood increment of a batch under the alternative
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Stationary.Info
namespace Crossing
open ProductTest Samples Real
open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I] {P Q : Law X}
    {A c p q s δ w : ℝ} {j r k N : ℕ}
    {Z O : Type} {S : Menu Z} {f : I → O → ℝ} {K : Z → I → ℝ}

def bad (P Q : Law X) (s : ℝ) (x : X) := if s < -ratio P Q x then (1:ℝ) else 0

theorem negative_tail (hp : full P) (hq : full Q) (s : ℝ) :
    P.avg (bad P Q s) ≤ exp (-s) := by
  refine le_trans (b := ∑ x, exp (-s) * Q.p x) (sum_le_sum fun x _ => ?_) ?_
  · unfold bad
    split
    next h =>
      rw [mul_one]
      exact ((div_lt_iff₀ (hq x)).mp ((log_lt_iff_lt_exp (div_pos (hp x) (hq x))).mp
        (show ratio P Q x < -s by linarith))).le
    rw [mul_zero]
    exact mul_nonneg (exp_pos _).le (hq x).le
  rw [← mul_sum,Q.total,mul_one]

theorem negative_value (hp : 0 < p) (hq : 0 < q) :
    p * max 0 (-log (p/q)) ≤ q := by
  rw [← log_inv,inv_div]
  rcases le_total (log (q/p)) 0 with h | h
  · rw [max_eq_left h,mul_zero]
    exact hq.le
  rw [max_eq_right h,mul_comm]
  exact (le_div_iff₀ hp).mp (log_le_self (div_pos hq hp).le)

theorem negative_mean (hp : full P) (hq : full Q) :
    P.avg (fun x => max 0 (-ratio P Q x)) ≤ 1 :=
  (sum_le_sum (s := univ) fun x _ => negative_value (hp x) (hq x)).trans_eq Q.total

theorem positive_mean (hp : full P) (hq : full Q) :
    P.avg (fun x => max 0 (ratio P Q x)) ≤ divergence P Q + 1 := by
  have he (x) : max 0 (ratio P Q x) = ratio P Q x + max 0 (-ratio P Q x) := by
    rcases le_total (ratio P Q x) 0 with h | h
    · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),add_neg_cancel]
    rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),add_zero]
  simp_rw [he]
  rw [Law.add]
  exact add_le_add le_rfl (negative_mean hp hq)

#print axioms negative_tail
#print axioms positive_mean

end Crossing
end QuantumLearning.Stationary.Info
