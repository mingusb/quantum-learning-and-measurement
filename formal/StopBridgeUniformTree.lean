import StopBridgeRootPairs
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

lemma two_thirds (B : Multiset ℕ) : 2/3 ≤ part B + 2/3 * shrink B ^ 3 := by
  have hh := three_halves (sq_nonneg (shrink B)) (show (0:ℝ) ≤ 1 by norm_num)
  rw [Real.sqrt_one,Real.sqrt_sq (shrink_nonneg B)] at hh
  linarith [shrink_sq B]

lemma drawStep_fraction (h : B ≠ 0) {J : ℕ → ℝ}
    (ih : ∀ i ∈ B, 2/3 * totalRoot L (B.erase i) ^ 2 ≤ J i) :
    2/3 * totalRoot L B ^ 2 ≤ drawStep L B J := by
  refine (mul_le_mul_of_nonneg_right (two_thirds B) (sq_nonneg _)).trans ?_
  rw [drawStep,add_mul,mul_assoc]
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_left (draw_square h L) (by norm_num : (0:ℝ) ≤ 2/3)).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ih i (Multiset.mem_toFinset.mp hi)) ((draw_law h).nonneg i hi)

def Tree.sampling (L : ℕ) : Tree → Multiset ℕ → ℝ
  | .endRun, _ => 0
  | .node _ c, B => drawStep L B (fun i => Tree.sampling L (c i) (B.erase i))

namespace Stock

lemma sampling_fraction (h : Stock B t) (L : ℕ) :
    2/3 * totalRoot L B ^ 2 ≤ Tree.sampling L t B := by
  induction t generalizing B with
  | endRun => simp [h.empty,Tree.sampling]
  | node d c ih =>
    rw [Tree.sampling]
    exact drawStep_fraction h.nonempty fun i hi => ih i (h.child (h.available.mpr hi))

lemma sampling_nonneg (h : Stock B t) (L : ℕ) : 0 ≤ Tree.sampling L t B :=
  le_trans (by positivity) (h.sampling_fraction L)

lemma sampling_root (h : Stock B t) (L : ℕ) :
    totalRoot L B - L ≤ √(Tree.sampling L t B) := by
  induction t generalizing B with
  | endRun => simp [h.empty,Tree.sampling]
  | node d c ih =>
    rw [Tree.sampling]
    apply drawStep_lower h.nonempty
    · exact fun i hi => (h.child (h.available.mpr hi)).sampling_nonneg L
    exact fun i hi => ih i (h.child (h.available.mpr hi))

lemma uniform_le (h : Stock B t) (hc : Cap B L) :
    Tree.sampling L t B ≤ t.stopped := by
  induction t generalizing B with
  | endRun => exact le_rfl
  | node d c ih =>
    have hq := draw_law h.nonempty
    rw [← h.choices] at hq
    rw [Tree.sampling,drawStep_eq,← h.choices]
    refine le_trans (add_le_add le_rfl ?_) (Tree.policy d c (h.limit hc) hq)
    exact sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (ih i (h.child hi) (hc.erase i)) (hq.nonneg i hi)

theorem inventory (h : Stock B t) (hc : Cap B L) :
    totalRoot L B - L ≤ √t.stopped ∧ 2/3 * totalRoot L B ^ 2 ≤ t.stopped ∧
      t.stopped ≤ totalRoot L B ^ 2 :=
  ⟨(h.sampling_root L).trans (Real.sqrt_le_sqrt (h.uniform_le hc)),
    (h.sampling_fraction L).trans (h.uniform_le hc),h.upper hc⟩

end Stock

#print axioms Stock.sampling_fraction
#print axioms Stock.sampling_root
#print axioms Stock.inventory
end QuantumLearning.StopBridge.Prices
