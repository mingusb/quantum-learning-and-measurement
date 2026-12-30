import StopBridgeSampling
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

def tangent (L : ℕ) (B : Multiset ℕ) (x : ℕ → ℝ) :=
  totalRoot L B * ∑ j ∈ range L, x j / √(levels B j)

def ratioRoot (B : Multiset ℕ) (x : ℕ → ℝ) (j : ℕ) := √(x j) / √(levels B j)

variable {x : ℕ → ℝ}

lemma ratio_cancel (h : ∀ j, 0 ≤ x j) (hle : ∀ j, x j ≤ levels B j) (j : ℕ) :
    √(levels B j) * ratioRoot B x j = √(x j) := by
  rcases (levels_nonneg B j).eq_or_lt with hz|hp
  · rw [show x j = 0 from (hle j).trans_eq hz.symm |>.antisymm (h j),← hz,Real.sqrt_zero,zero_mul]
  exact mul_div_cancel₀ _ (Real.sqrt_pos_of_pos hp).ne'

lemma ratio_square (h : ∀ j, 0 ≤ x j) (hle : ∀ j, x j ≤ levels B j) (j : ℕ) :
    √(levels B j) * ratioRoot B x j ^ 2 = x j / √(levels B j) := by
  rw [sq,← mul_assoc,ratio_cancel h hle,ratioRoot,← mul_div_assoc,← sq,Real.sq_sqrt (h j)]

lemma tangent_identity (h : ∀ j, 0 ≤ x j) (hle : ∀ j, x j ≤ levels B j) (L : ℕ) :
    2 * (tangent L B x - spanSum L x ^ 2) =
      ∑ i ∈ range L, ∑ j ∈ range L,
        √(levels B i) * √(levels B j) * (ratioRoot B x i - ratioRoot B x j) ^ 2 := by
  rw [← dispersion (range L) (fun i => √(levels B i)) (ratioRoot B x)]
  simp only [tangent,totalRoot,spanSum,ratio_square h hle,ratio_cancel h hle]

lemma tangent_bound (h : ∀ j, 0 ≤ x j) (hle : ∀ j, x j ≤ levels B j) (L : ℕ) :
    spanSum L x ^ 2 ≤ tangent L B x := by
  have hh : 0 ≤ 2 * (tangent L B x - spanSum L x ^ 2) := by
    rw [tangent_identity h hle]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  linarith

lemma tangent_strict (h : ∀ j, 0 ≤ x j) (hle : ∀ j, x j ≤ levels B j)
    (hi : i < L) (hj : j < L) (hp : 0 < levels B i) (hq : 0 < levels B j)
    (hne : x i * levels B j ≠ x j * levels B i) :
    spanSum L x ^ 2 < tangent L B x := by
  have diff : ratioRoot B x i ≠ ratioRoot B x j := by
    intro he
    have hh := congrArg (· ^ 2) he
    rw [ratioRoot,ratioRoot,div_pow,div_pow,Real.sq_sqrt (h i),Real.sq_sqrt (h j),
      Real.sq_sqrt hp.le,Real.sq_sqrt hq.le] at hh
    exact hne ((div_eq_div_iff hp.ne' hq.ne').mp hh)
  have hh : 0 < 2 * (tangent L B x - spanSum L x ^ 2) := by
    rw [tangent_identity h hle]
    refine sum_pos' (fun _ _ => sum_nonneg fun _ _ => by positivity) ⟨i,mem_range.mpr hi,?_⟩
    refine sum_pos' (fun _ _ => by positivity) ⟨j,mem_range.mpr hj,?_⟩
    exact mul_pos (mul_pos (Real.sqrt_pos_of_pos hp) (Real.sqrt_pos_of_pos hq))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr diff))
  linarith

lemma Weights.tangent_sum (h : Weights B.toFinset q) (L : ℕ) :
    tangent L B (reach B.toFinset q) +
      ∑ i ∈ B.toFinset, q i * tangent L B (levels (B.erase i)) = totalRoot L B ^ 2 := by
  unfold tangent
  simp_rw [← mul_assoc, mul_comm (q _) (totalRoot L B), mul_assoc]
  rw [← Finset.mul_sum,← mul_add,sq]
  apply congrArg (totalRoot L B * ·)
  simp_rw [Finset.mul_sum,← mul_div_assoc]
  rw [sum_comm (s:=B.toFinset),← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [← sum_div,h.remaining,← add_div,add_sub_cancel,Real.div_sqrt]

#print axioms tangent_strict
#print axioms Weights.tangent_sum
end QuantumLearning.StopBridge.Prices
