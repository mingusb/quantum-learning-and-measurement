import StopHullSolve
import StopHullSharp

/-!
# Correctness of the hull algorithm

This theorem includes ties, gaps and all-zero widths. The output carries
both the maximizing distribution and every exact nonnegative tail root.
No nonnegativity assumption is needed on the continuation values.
-/

open Finset
noncomputable section
namespace QuantumLearning.StopHull
open StopTail

variable {n k : ℕ} {A B s : ℕ → ℝ} {r : Solution ℝ}

structure Correct (n : ℕ) (A B : ℕ → ℝ) (r : Solution ℝ) : Prop
    extends Optimal n A B r.value r.mass where
  square_roots : ∀ i, √(tail n r.mass i) = r.roots i

theorem point_sum (hk : 0 < k) (hn : k ≤ n) (B : ℕ → ℝ) :
    ∑ i ∈ range n, point k i * B (i + 1) = B k := by
  cases k with
  | zero => exact (lt_irrefl _ hk).elim
  | succ k =>
    have hi : k < n := hn
    simp [point,ite_mul,hi]

theorem point_feasible (hk : 0 < k) (hn : k ≤ n) :
    IsLaw n (point k) := by
  constructor
  · intro i _
    unfold point
    split <;> norm_num
  · simpa using point_sum hk hn (fun _ => 1)

theorem point_tail (hk : 0 < k) (hn : k ≤ n) (i : ℕ) :
    tail n (point k) i = if i < k then 1 else 0 := by
  cases k with
  | zero => exact (lt_irrefl _ hk).elim
  | succ k =>
    have hi : k < n := hn
    simp [tail,point,hi]

theorem point_response (hk : 0 < k) (hn : k ≤ n) (A : ℕ → ℝ) :
    response n A (point k) = A k - A 0 := by
  have hset : (range n).filter (· < k) = range k := by
    ext i
    simp only [mem_filter,mem_range,and_iff_right_iff_imp]
    exact fun h => h.trans_le hn
  rw [response, ← width_sum A k, ← hset, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [point_tail hk hn]
  split <;> simp

theorem point_objective (hk : 0 < k) (hn : k ≤ n) (A B : ℕ → ℝ) :
    objective n A B (point k) = (A k - A 0) ^ 2 + B k := by
  rw [objective, point_sum hk hn, point_response hk hn]

theorem Dual.alternative_width (h : Dual n A B (B k) s) (hk : 0 < k) (hn : k ≤ n) :
    A k = 0 := by
  have hh := h.upper (point_feasible hk hn)
  rw [point_objective hk hn,h.origin,sub_zero] at hh
  exact sq_eq_zero_iff.mp (le_antisymm (by linarith only [hh]) (sq_nonneg _))

private theorem point_correct (hk : 0 < k) (hn : k ≤ n)
    (h : ∀ w, IsLaw n w → objective n A B w ≤ B k) :
    Correct n A B (sure B k) := by
  have hp := point_feasible hk hn
  refine ⟨⟨hp,le_antisymm (h _ hp) ?_,h⟩,?_⟩
  · simp only [sure,point_objective hk hn]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · intro i
    simp only [sure,point_tail hk hn]
    split <;> simp

theorem Verified.correct (h : Verified n A B r) : Correct n A B r := by
  cases h with
  | active hc => exact ⟨hc.optimum,hc.sqrt_tail⟩
  | alternative hk hn hd => exact point_correct hk hn fun _ hw => hd.upper hw
  | @empty k hk hn hz hb =>
    apply point_correct hk hn
    intro w hw
    have he : response n A w = 0 :=
      sum_eq_zero fun i hi => by rw [hz i (mem_range.mp hi),zero_mul]
    rw [objective, he, zero_pow (by decide : 2 ≠ 0), zero_add]
    calc
      _ ≤ ∑ i ∈ range n, w i * B k :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (hb _ (Nat.succ_pos i) (mem_range.mp hi)) (hw.nonneg i (mem_range.mp hi))
      _ = _ := by rw [← Finset.sum_mul, hw.mass, one_mul]

/-- Nondecreasing cumulative widths and any real continuations. -/
theorem solve_correct (h₀ : A 0 = 0) (ha : Monotone A) (B : ℕ → ℝ) (hn : 0 < n) :
    Correct n A B (solve A B n) :=
  (solve_verified h₀ ha B hn).correct

theorem solve_greatest (h₀ : A 0 = 0) (ha : Monotone A) (B : ℕ → ℝ) (hn : 0 < n) :
    IsGreatest {v | ∃ w, IsLaw n w ∧ objective n A B w = v} (solve A B n).value :=
  (solve_correct h₀ ha B hn).toOptimal.greatest

#print axioms point_feasible
#print axioms point_tail
#print axioms point_response
#print axioms point_objective
#print axioms Dual.alternative_width
#print axioms Verified.correct
#print axioms solve_correct
#print axioms solve_greatest

end QuantumLearning.StopHull
