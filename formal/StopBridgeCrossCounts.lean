import StopBridgeSampling
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

lemma draw_mark_mul (B : Multiset ℕ) (h : j ≤ k) (f : ℝ → ℝ) :
    ∑ i ∈ B.toFinset, draw B i * (f (mark i j) * mark i k) =
      f 1 * (levels B k / B.card) := by
  rw [← draw_mark,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases he : k < i
  · simp [mark,he,h.trans_lt he,mul_comm]
  simp [mark,he]

lemma draw_after (B : Multiset ℕ) (h : j ≤ k) (f : ℝ → ℝ) :
    ∑ i ∈ B.toFinset, draw B i * (f (mark i j) * levels (B.erase i) k) =
      levels B k * ((∑ i ∈ B.toFinset, draw B i * f (mark i j)) - f 1 / B.card) := by
  have he (i) (hi : i ∈ B.toFinset) :
      draw B i * (f (mark i j) * levels (B.erase i) k) =
        draw B i * f (mark i j) * levels B k - draw B i * (f (mark i j) * mark i k) := by
    rw [levels_erase (Multiset.mem_toFinset.mp hi),mul_sub,mul_sub,mul_assoc]
  rw [sum_congr rfl he,sum_sub_distrib,← sum_mul,draw_mark_mul B h]
  ring

lemma draw_cross (B : Multiset ℕ) (h : j ≤ k) :
    levels B j * (∑ i ∈ B.toFinset,
      draw B i * (√(levels (B.erase i) j) * levels (B.erase i) k)) =
    levels B k * (∑ i ∈ B.toFinset,
      draw B i * (√(levels (B.erase i) j) * levels (B.erase i) j)) := by
  let f (t : ℝ) := √(levels B j - t)
  have he (l : ℕ) (i) (hi : i ∈ B.toFinset) :
      draw B i * (√(levels (B.erase i) j) * levels (B.erase i) l) =
        draw B i * (f (mark i j) * levels (B.erase i) l) := by
    unfold f
    rw [levels_erase (Multiset.mem_toFinset.mp hi) j]
  rw [sum_congr rfl (he k),sum_congr rfl (he j),draw_after B h,draw_after B le_rfl,mul_left_comm]

lemma three_halves {x μ : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ μ) :
    (3*x - μ) * √μ ≤ 2 * (√x * x) := by
  have hh := mul_nonneg (sq_nonneg (√x - √μ))
    (show 0 ≤ 2*√x + √μ by positivity)
  have he := Real.sq_sqrt hx
  have hf := Real.sq_sqrt hm
  linarith [congrArg (· * √x) he,congrArg (· * √μ) hf,congrArg (· * √μ) he]

lemma Weights.three_halves {D : Finset ℕ} (h : Weights D q) {x : ℕ → ℝ} {μ : ℝ}
    (hx : ∀ i ∈ D, 0 ≤ x i) (hm : ∑ i ∈ D, q i * x i = μ) :
    √μ * μ ≤ ∑ i ∈ D, q i * (√(x i) * x i) := by
  have hn : 0 ≤ μ := hm ▸ sum_nonneg fun i hi => mul_nonneg (h.nonneg i hi) (hx i hi)
  have hh := sum_le_sum (s:=D) (fun i hi =>
    mul_le_mul_of_nonneg_left (Prices.three_halves (hx i hi) hn) (h.nonneg i hi))
  have he : ∑ i ∈ D, q i * ((3*x i - μ) * √μ) =
      (3 * (∑ i ∈ D, q i * x i) - μ) * √μ := by
    simp only [← mul_assoc _ _ (Real.sqrt μ),← sum_mul,mul_sub,sum_sub_distrib,h.average,
      mul_left_comm (q _) (3:ℝ),← Finset.mul_sum]
  have hf : ∑ i ∈ D, q i * (2 * (√(x i) * x i)) =
      2 * ∑ i ∈ D, q i * (√(x i) * x i) := by
    simp only [mul_left_comm (q _) (2:ℝ),Finset.mul_sum]
  rw [he,hf,hm] at hh
  linarith

#print axioms draw_cross
#print axioms Weights.three_halves
end QuantumLearning.StopBridge.Prices
