import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp moment bounds for a coherent stopping block

The index j in range n stands for the endpoint b(j+1).  The zeroth
tail is the probability of making at least the first call.  All the
conditions on the grid and the law concern their finite prefixes only.
-/

open Finset
noncomputable section
namespace QuantumLearning.StopTail

/-- Strictly increasing integer endpoints including the initial zero. -/
structure Grid (n : ℕ) where
  b : ℕ → ℕ
  origin : b 0 = 0
  step : ∀ j < n, b j < b (j + 1)

/-- A law on the n positive stopping lengths. -/
structure IsLaw (n : ℕ) (q : ℕ → ℝ) : Prop where
  nonneg : ∀ j < n, 0 ≤ q j
  mass : ∑ j ∈ range n, q j = 1

def tail (n : ℕ) (q : ℕ → ℝ) (j : ℕ) : ℝ := ∑ k ∈ Ico j n, q k

variable {n : ℕ} {q : ℕ → ℝ}

theorem IsLaw.pos (hq : IsLaw n q) : 0 < n := by
  by_contra! h
  have hm := hq.mass
  simp [Nat.eq_zero_of_le_zero h] at hm

theorem IsLaw.tail_zero (hq : IsLaw n q) : tail n q 0 = 1 := by
  rw [tail, ← range_eq_Ico, hq.mass]

theorem IsLaw.tail_nonneg (hq : IsLaw n q) (j : ℕ) : 0 ≤ tail n q j :=
  sum_nonneg fun k hk => hq.nonneg k (mem_Ico.mp hk).2

/-- Finite summation by parts with right endpoints. -/
theorem tail_sum (n : ℕ) (q f : ℕ → ℝ) :
    ∑ j ∈ range n, (f (j + 1) - f j) * tail n q j =
      ∑ k ∈ range n, (f (k + 1) - f 0) * q k := by
  have he (j : ℕ) : Ico j n = (range n).filter (j ≤ ·) := by
    ext k
    simp [and_comm]
  simp only [tail, he, sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hr : (range n).filter (· ≤ k) = range (k + 1) := by
    ext j
    simp only [mem_filter, mem_range]
    have := mem_range.mp hk
    omega
  rw [← sum_filter, hr, ← Finset.sum_mul, sum_range_sub]

namespace Grid

variable (g : Grid n)

def width (j : ℕ) : ℝ := (g.b (j + 1) : ℝ) - g.b j

def height (j : ℕ) : ℝ := (g.b (j + 1) : ℝ) + g.b j

def mean (q : ℕ → ℝ) : ℝ := ∑ j ∈ range n, (g.b (j + 1) : ℝ) * q j

def second (q : ℕ → ℝ) : ℝ := ∑ j ∈ range n, (g.b (j + 1) : ℝ) ^ 2 * q j

def J (q : ℕ → ℝ) : ℝ := (∑ j ∈ range n, g.width j * √(tail n q j)) ^ 2

def weight (a : ℝ) (j : ℕ) : ℝ := g.width j / (g.height j + a)

def factor (a : ℝ) : ℝ := ∑ j ∈ range n, g.weight a j

/-- The scaled root of the survival probability. -/
def scaled (a : ℝ) (q : ℕ → ℝ) (j : ℕ) : ℝ := (g.height j + a) * √(tail n q j)

theorem mean_eq (q : ℕ → ℝ) :
    g.mean q = ∑ j ∈ range n, g.width j * tail n q j := by
  simpa [mean, width, g.origin] using (tail_sum n q (fun j => (g.b j : ℝ))).symm

theorem second_eq (q : ℕ → ℝ) :
    g.second q = ∑ j ∈ range n, g.width j * g.height j * tail n q j := by
  let f (j : ℕ) : ℝ := (g.b j : ℝ) ^ 2
  have ho : f 0 = 0 := by unfold f; rw [g.origin]; norm_num
  have hd (j : ℕ) : g.width j * g.height j = f (j + 1) - f j := by
    unfold width height f
    ring
  have h := (tail_sum n q f).symm
  simp only [ho, sub_zero] at h
  simp only [hd]
  exact h

theorem width_pos {j : ℕ} (hj : j < n) : 0 < g.width j :=
  sub_pos.mpr (Nat.cast_lt.mpr (g.step j hj))

theorem height_pos {j : ℕ} (hj : j < n) : 0 < g.height j :=
  add_pos_of_pos_of_nonneg
    (lt_of_le_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr (g.step j hj))) (Nat.cast_nonneg _)

variable {a : ℝ}

theorem weight_pos (ha : 0 ≤ a) {j : ℕ} (hj : j < n) : 0 < g.weight a j :=
  div_pos (g.width_pos hj) (add_pos_of_pos_of_nonneg (g.height_pos hj) ha)

theorem factor_pos (ha : 0 ≤ a) (hn : 0 < n) : 0 < g.factor a :=
  sum_pos (fun _ hj => g.weight_pos ha (mem_range.mp hj)) ⟨0, mem_range.mpr hn⟩

theorem J_eq (ha : 0 ≤ a) (q : ℕ → ℝ) :
    g.J q = (∑ j ∈ range n, g.weight a j * g.scaled a q j) ^ 2 := by
  unfold J
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hd := add_pos_of_pos_of_nonneg (g.height_pos (mem_range.mp hj)) ha
  rw [weight, scaled, ← mul_assoc, div_mul_cancel₀ _ hd.ne']

theorem moment_eq (ha : 0 ≤ a) (hq : IsLaw n q) :
    g.second q + a * g.mean q = ∑ j ∈ range n, g.weight a j * (g.scaled a q j) ^ 2 := by
  rw [g.second_eq, g.mean_eq, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hd := add_pos_of_pos_of_nonneg (g.height_pos (mem_range.mp hj)) ha
  rw [weight, scaled, mul_pow, Real.sq_sqrt (hq.tail_nonneg j)]
  field_simp

end Grid

/-- The weighted Cauchy gap as a sum of pairwise discrepancies. -/
theorem dispersion (s : Finset ℕ) (w x : ℕ → ℝ) :
    2 * ((∑ i ∈ s, w i) * (∑ i ∈ s, w i * (x i) ^ 2) - (∑ i ∈ s, w i * x i) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * (x i - x j) ^ 2 := by
  have he (i j : ℕ) : w i * w j * (x i - x j) ^ 2 =
      w i * (w j * (x j) ^ 2) + (w i * (x i) ^ 2) * w j -
      2 * (w i * x i) * (w j * x j) := by ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

namespace Grid

variable (g : Grid n) {a : ℝ}

/-- Exact stability identity, including zero survival probabilities. -/
theorem gap_eq (ha : 0 ≤ a) (hq : IsLaw n q) :
    2 * (g.factor a * (g.second q + a * g.mean q) - g.J q) =
      ∑ i ∈ range n, ∑ j ∈ range n,
        g.weight a i * g.weight a j * (g.scaled a q i - g.scaled a q j) ^ 2 := by
  rw [factor, g.moment_eq ha hq, g.J_eq ha]
  exact dispersion _ _ _

theorem bound (ha : 0 ≤ a) (hq : IsLaw n q) :
    g.J q ≤ g.factor a * (g.second q + a * g.mean q) := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < 2 by norm_num)
  rw [g.gap_eq ha hq]
  exact sum_nonneg fun i hi => sum_nonneg fun j hj =>
    mul_nonneg (mul_nonneg (g.weight_pos ha (mem_range.mp hi)).le
      (g.weight_pos ha (mem_range.mp hj)).le) (sq_nonneg _)

end Grid

#print axioms tail_sum
#print axioms Grid.mean_eq
#print axioms Grid.second_eq
#print axioms Grid.moment_eq
#print axioms dispersion
#print axioms Grid.gap_eq
#print axioms Grid.bound

end QuantumLearning.StopTail
