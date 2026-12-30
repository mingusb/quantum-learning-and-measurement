import LearnBridgeEnsemble

/-!
# Deterministic endpoint selection from the joint moment bounds
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest

variable {X Y E : Type*} [Fintype X] [Fintype Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Law X} {Q : Law Y} {a u : X → E} {b : Y → E} {r c : ℝ}


theorem pick_endpoint (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ y, ‖b y‖ ≤ 1)
    (hr : 0 < r) (he : energy P Q a b = r) :
    ∃ f : X → ℝ, (∀ x, |f x| ≤ 1) ∧ 0 < ‖vector P a f‖ ∧
      r * (r + ‖vector P a f‖^2) <
        (4 * Real.exp 1) * Q.avg (fun y => ⟪vector P a f,b y⟫^2) := by
  obtain ⟨m, R, g, hg, hu, hl⟩ := random_endpoint ha hb hr he
  have hh : ∃ i, r * (r + ‖vector P a (g i)‖^2) <
      (4 * Real.exp 1) * Q.avg (fun y => ⟪vector P a (g i),b y⟫^2) := by
    by_contra! h
    have hu' := R.mono h
    rw [R.left, R.left, R.add, R.const] at hu'
    have hl' := (mul_le_mul_of_nonneg_left hl
      (show 0 ≤ 4 * Real.exp 1 by positivity)).trans hu'
    rw [show (4 * Real.exp 1) * (3/4 * Real.exp (-1) * r^2) = 3 * r^2 by
      calc
        _ = 3 * (Real.exp 1 * Real.exp (-1)) * r^2 := by ring
        _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]] at hl'
    nlinarith only [hl', mul_le_mul_of_nonneg_left hu hr.le, sq_pos_of_pos hr]
  obtain ⟨i, hi⟩ := hh
  refine ⟨g i, hg i, norm_pos_iff.mpr ?_, hi⟩
  intro hz
  simp only [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, inner_zero_left,
    Q.const, mul_zero] at hi
  exact (not_lt.mpr (mul_self_nonneg _)) hi

#print axioms pick_endpoint

end QuantumLearning.ProductTest
