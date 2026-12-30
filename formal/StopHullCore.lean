import StopTailSharp

/-!
# A certificate for the stopping Bellman problem

Endpoint j is numbered from 1 through n. It has cumulative width A j
and continuation value B j. As in StopTail, the mass on this endpoint
is q (j - 1). Interval i goes from A i to A (i + 1).

The geometric data are defined over an ordered field. In particular,
the slopes, tail roots and masses can all be computed using rationals.
The probability optimization itself will allow every real law.
-/

open Finset
namespace QuantumLearning.StopHull

variable {K : Type*} [Field K] {A B s : ℕ → K} {x : K} {i j m n : ℕ}

def width (A : ℕ → K) (i : ℕ) := A (i + 1) - A i

def price (A s : ℕ → K) (j : ℕ) := ∑ i ∈ range j, width A i * s i

def charge (A s : ℕ → K) (j : ℕ) := ∑ i ∈ range j, width A i / s i

/-- The cutoff m can be earlier than n when final widths coincide. -/
def root (s : ℕ → K) (m i : ℕ) := if i < m then s 0 / s i else 0

def law (s : ℕ → K) (m i : ℕ) := root s m i ^ 2 - root s m (i + 1) ^ 2

def point (k i : ℕ) : K := if i + 1 = k then 1 else 0

theorem price_zero (A s : ℕ → K) : price A s 0 = 0 := by simp [price]

theorem price_succ (A s : ℕ → K) (i : ℕ) :
    price A s (i + 1) = price A s i + width A i * s i :=
  sum_range_succ _ _

theorem charge_zero (A s : ℕ → K) : charge A s 0 = 0 := by simp [charge]

theorem charge_succ (A s : ℕ → K) (i : ℕ) :
    charge A s (i + 1) = charge A s i + width A i / s i :=
  sum_range_succ _ _

theorem width_sum (A : ℕ → K) (j : ℕ) :
    ∑ i ∈ range j, width A i = A j - A 0 := sum_range_sub A j

theorem width_Ico (A : ℕ → K) (h : i ≤ j) :
    ∑ k ∈ Ico i j, width A k = A j - A i := by
  rw [sum_Ico_eq_sub _ h, width_sum, width_sum]
  ring

theorem price_const (h₀ : A 0 = 0) (x : K) (j : ℕ) :
    price A (fun _ => x) j = x * A j := by
  rw [price, ← Finset.sum_mul, width_sum, h₀, sub_zero, mul_comm]

theorem charge_const (h₀ : A 0 = 0) (x : K) (j : ℕ) :
    charge A (fun _ => x) j = A j / x := by
  simp only [charge, div_eq_mul_inv, ← Finset.sum_mul, width_sum, h₀, sub_zero]

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem width_nonneg (ha : Monotone A) (i : ℕ) : 0 ≤ width A i :=
  sub_nonneg.mpr (ha (Nat.le_succ i))

omit [IsStrictOrderedRing K] in
theorem width_zero (ha : Monotone A) (he : A m = A n) (hm : m ≤ i) (hn : i < n) :
    width A i = 0 := by
  apply sub_eq_zero.mpr
  exact le_antisymm ((ha hn).trans (he.symm.trans_le (ha hm))) (ha (Nat.le_succ i))

/-- The normalized positive slopes and supporting inequalities alone
give an upper bound. Equality requires additional contact conditions. -/
structure Dual (n : ℕ) (A B : ℕ → K) (x : K) (s : ℕ → K) : Prop where
  origin : A 0 = 0
  sorted : Monotone A
  positive : ∀ i, 0 < s i
  unit : charge A s n = 1
  below : ∀ j, 0 < j → j ≤ n → B j + price A s j ≤ x

structure Certificate (n : ℕ) (A B : ℕ → K) (x : K) (s : ℕ → K) (m : ℕ) : Prop
    extends Dual n A B x s where
  ordered : Monotone s
  active : 0 < m
  last : m ≤ n
  span : A m = A n
  endpoint : B m + price A s m = x
  contact : ∀ j, 0 < j → j < m → s (j - 1) < s j → B j + price A s j = x

variable (h : Certificate n A B x s m)

omit [IsStrictOrderedRing K] in
include h in
theorem Certificate.root_zero : root s m 0 = 1 := by
  rw [root, ite_eq_left h.active, div_self (h.positive 0).ne']

include h in
theorem Certificate.root_nonneg (i : ℕ) : 0 ≤ root s m i := by
  unfold root
  split
  · exact div_nonneg (h.positive _).le (h.positive _).le
  · exact le_rfl

include h in
theorem Certificate.root_anti : Antitone (root s m) := by
  intro i j hij
  by_cases hj : j < m
  · rw [root, root, ite_eq_left hj, ite_eq_left (hij.trans_lt hj)]
    exact div_le_div_of_nonneg_left (h.positive 0).le (h.positive i) (h.ordered hij)
  · rw [root, ite_eq_right hj]
    exact h.root_nonneg i

include h in
theorem Certificate.mass_nonneg (i : ℕ) : 0 ≤ law s m i :=
  sub_nonneg.mpr (pow_le_pow_left₀ (h.root_nonneg _) (h.root_anti (Nat.le_succ i)) _)

omit [IsStrictOrderedRing K] in
include h in
theorem Certificate.mass_total : ∑ i ∈ range n, law s m i = 1 := by
  unfold law
  rw [sum_range_sub', h.root_zero, root, ite_eq_right (not_lt.mpr h.last)]
  norm_num

omit [IsStrictOrderedRing K] in
include h in
theorem Certificate.mass_contact (i : ℕ) (hp : 0 < law s m i) :
    B (i + 1) + price A s (i + 1) = x := by
  have hi : i < m := by
    by_contra! hn
    simp [law, root, not_lt.mpr hn, not_lt.mpr (hn.trans (Nat.le_succ i))] at hp
  rcases Nat.eq_or_lt_of_le hi with he | he
  · subst m
    exact h.endpoint
  · apply h.contact (i + 1) (Nat.succ_pos i) he
    rw [Nat.add_sub_cancel]
    refine (h.ordered (Nat.le_succ i)).lt_of_ne ?_
    intro hs
    simp [law, root, hi, he, hs] at hp

#print axioms width_Ico
#print axioms price_const
#print axioms charge_const
#print axioms Certificate.root_zero
#print axioms Certificate.root_anti
#print axioms Certificate.mass_nonneg
#print axioms Certificate.mass_total
#print axioms Certificate.mass_contact

end QuantumLearning.StopHull
