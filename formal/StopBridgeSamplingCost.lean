import StopBridgeRootLoss
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

lemma Weights.root_mean {D : Finset ℕ} (h : Weights D q) {J : ℕ → ℝ}
    (hp : ∀ i ∈ D, 0 ≤ J i) :
    (∑ i ∈ D, q i * √(J i)) ^ 2 ≤ ∑ i ∈ D, q i * J i := by
  have hh := sum_sq_le_sum_mul_sum_of_sq_le_mul D (r:=fun i => q i * √(J i))
    (f:=q) (g:=fun i => q i * J i) h.nonneg
    (fun i hi => mul_nonneg (h.nonneg i hi) (hp i hi)) (fun i hi => by
      rw [mul_pow,Real.sq_sqrt (hp i hi),sq,mul_assoc])
  rwa [h.mass,one_mul] at hh

lemma binary_root (B : Multiset ℕ) (x y : ℝ) :
    (part B * x + shrink B * y) ^ 2 ≤ part B * x ^ 2 + y ^ 2 := by
  have hh := mul_nonneg (part_nonneg B) (sq_nonneg (shrink B * x - y))
  have he := congrArg (· * x^2 * part B) (shrink_sq B)
  have hf := congrArg (· * y^2) (shrink_sq B)
  linarith

def drawStep (L : ℕ) (B : Multiset ℕ) (J : ℕ → ℝ) :=
  part B * totalRoot L B ^ 2 + ∑ i ∈ B.toFinset, draw B i * J i

variable {J : ℕ → ℝ}

lemma drawStep_eq (L : ℕ) (B : Multiset ℕ) (J : ℕ → ℝ) :
    drawStep L B J =
      reward L B.toFinset (draw B) + ∑ i ∈ B.toFinset, draw B i * J i := by
  rw [drawStep,draw_reward,part_mul]

lemma drawStep_nonneg (h : B ≠ 0) (L : ℕ) (hp : ∀ i ∈ B, 0 ≤ J i) :
    0 ≤ drawStep L B J :=
  add_nonneg (mul_nonneg (part_nonneg B) (sq_nonneg _))
    (sum_nonneg fun i hi => mul_nonneg ((draw_law h).nonneg i hi) (hp i (Multiset.mem_toFinset.mp hi)))

lemma drawStep_root (h : B ≠ 0) (L : ℕ) (hp : ∀ i ∈ B, 0 ≤ J i) :
    part B * totalRoot L B + shrink B * (∑ i ∈ B.toFinset, draw B i * √(J i)) ≤
      √(drawStep L B J) := by
  apply Real.le_sqrt_of_sq_le
  exact (binary_root B _ _).trans (add_le_add le_rfl
    ((draw_law h).root_mean (fun i hi => hp i (Multiset.mem_toFinset.mp hi))))

lemma drawStep_lower (h : B ≠ 0) (hp : ∀ i ∈ B, 0 ≤ J i)
    (ih : ∀ i ∈ B, totalRoot L (B.erase i) - L ≤ √(J i)) :
    totalRoot L B - L ≤ √(drawStep L B J) := by
  have hh := sum_le_sum (s:=B.toFinset) (fun i hi =>
    mul_le_mul_of_nonneg_left (ih i (Multiset.mem_toFinset.mp hi)) ((draw_law h).nonneg i hi))
  simp only [mul_sub,sum_sub_distrib,(draw_law h).average] at hh
  have hr := mul_le_mul_of_nonneg_left
    ((sub_le_sub_right (draw_totalRoot h L) (L:ℝ)).trans hh) (shrink_nonneg B)
  refine le_trans ?_ (drawStep_root h L hp)
  have hs := congrArg (· * totalRoot L B) (shrink_sq B)
  have ht := mul_le_mul_of_nonneg_right (shrink_bound B) (Nat.cast_nonneg L)
  linarith

#print axioms drawStep_root
#print axioms drawStep_lower
end QuantumLearning.StopBridge.Prices
