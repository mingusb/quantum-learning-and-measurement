import StopBridgeOddMoments
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

def increment (i : ℕ) := √((i:ℝ)+1) - √(i:ℝ)

lemma increment_sum (n : ℕ) : ∑ i ∈ range n, increment i = √(n:ℝ) := by
  simpa only [increment,Nat.cast_succ,Nat.cast_zero,Real.sqrt_zero,sub_zero] using
    sum_range_sub (fun i : ℕ => √(i:ℝ)) n

lemma level_increment (B : Multiset ℕ) (j : ℕ) :
    √(levels B j) = ∑ i ∈ range B.card, if i < tall B j then increment i else 0 := by
  have he : (range B.card).filter (fun i => i < tall B j) = range (tall B j) := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    exact and_iff_right_of_imp (fun hi => hi.trans_le (tall_le B j))
  rw [← sum_filter,he,increment_sum,levels]

lemma totalRoot_sorted (B : Multiset ℕ) (L : ℕ) :
    totalRoot L B = ∑ i ∈ range B.card, (width L (tall B) i : ℝ) * increment i := by
  simp_rw [totalRoot,spanSum,level_increment B]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,width]

lemma increment_identity (i : ℕ) :
    increment i * (√((i:ℝ)+1) + √(i:ℝ)) = 1 := by
  rw [increment,mul_comm,← sq_sub_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  ring

lemma increment_bound (i : ℕ) (hi : 0 < i) : increment i ^ 2 ≤ 1 / (4*(i:ℝ)) := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr hi
  have hh : 4*(i:ℝ) ≤ (√((i:ℝ)+1)+√(i:ℝ))^2 := by
    have he : √(i:ℝ) ≤ √((i:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have hk := pow_le_pow_left₀ (show 0 ≤ 2*√(i:ℝ) by positivity)
      (show 2*√(i:ℝ) ≤ √((i:ℝ)+1)+√(i:ℝ) by linarith) 2
    rw [mul_pow,Real.sq_sqrt hp.le] at hk
    linarith
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq ?_
  rw [← mul_pow,increment_identity,one_pow]

lemma increment_harmonic (n : ℕ) :
    ∑ i ∈ range (n+1), increment i ^ 2 ≤ 1 + (harmonic n:ℝ) / 4 := by
  induction n with
  | zero => simp [increment,harmonic]
  | succ n ih =>
    rw [sum_range_succ,harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast]
    have he := increment_bound (n+1) (Nat.succ_pos _)
    rw [one_div,mul_inv_rev] at he
    linarith

lemma Cap.sorted (hc : Cap B L) :
    totalRoot L B ^ 2 ≤ energy B * (∑ i ∈ range B.card, increment i ^ 2) := by
  rw [totalRoot_sorted,hc.energy_sorted]
  exact sum_mul_sq_le_sq_mul_sq _ (fun i => (width L (tall B) i : ℝ)) increment

lemma energy_nonneg (B : Multiset ℕ) : 0 ≤ energy B :=
  (Nat.cast_nonneg _).trans (energy_ge B)

lemma Stock.sorted (h : Stock B t) (hc : Cap B L) :
    t.stopped ≤ energy B * (1 + (harmonic (B.card - 1) : ℝ) / 4) := by
  refine ((h.upper hc).trans hc.sorted).trans (mul_le_mul_of_nonneg_left ?_ (energy_nonneg B))
  cases B.card with
  | zero => simp [harmonic]
  | succ n => exact increment_harmonic n

#print axioms totalRoot_sorted
#print axioms Stock.sorted
end QuantumLearning.StopBridge.Prices
