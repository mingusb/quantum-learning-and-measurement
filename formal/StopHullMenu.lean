import StopHullRational

/-!
# Allowed endpoints and physical call widths

A menu keeps the actual durations in a strictly increasing integer grid.
Only the finite prefix matters. Its cumulative generator widths may
coincide and may vanish. A menu can be constructed from the individual
widths, including when successive permitted durations have gaps.
-/

open Finset
namespace QuantumLearning.StopHull
open StopTail

variable {K : Type*} [Field K] {n i j : ℕ}

def cumulative (g : Grid n) (w : ℕ → K) (j : ℕ) :=
  ∑ k ∈ range (g.b (min j n)), w k

theorem duration_mono (g : Grid n) (hij : i ≤ j) (hjn : j ≤ n) : g.b i ≤ g.b j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih ((Nat.le_succ j).trans hjn)).trans (g.step j hjn).le

theorem cumulative_eq (g : Grid n) (w : ℕ → K) (hj : j ≤ n) :
    cumulative g w j = ∑ k ∈ range (g.b j), w k := by rw [cumulative,min_eq_left hj]

theorem cumulative_zero (g : Grid n) (w : ℕ → K) : cumulative g w 0 = 0 := by
  simp [cumulative,g.origin]

theorem grouped_width (g : Grid n) (w : ℕ → K) (hi : i < n) :
    width (cumulative g w) i = ∑ k ∈ Ico (g.b i) (g.b (i + 1)), w k := by
  rw [width,cumulative_eq _ _ hi,cumulative_eq _ _ hi.le,sum_Ico_eq_sub _ (g.step i hi).le]

variable [LinearOrder K]

structure Menu (K : Type*) [Field K] [LinearOrder K] where
  count : ℕ
  positive : 0 < count
  grid : Grid count
  total : ℕ → K
  origin : total 0 = 0
  sorted : Monotone total

/-- Extend a finite sorted table constantly after its last used entry. -/
def table (g : Grid n) (hn : 0 < n) (A : ℕ → K) (h₀ : A 0 = 0)
    (ha : ∀ i < n, A i ≤ A (i + 1)) : Menu K where
  count := n
  positive := hn
  grid := g
  total := fun i => A (min i n)
  origin := by simp [h₀]
  sorted := by
    apply monotone_nat_of_le_succ
    intro i
    by_cases hi : i < n
    · rw [min_eq_left hi.le, min_eq_left hi]
      exact ha i hi
    · have hh := not_lt.mp hi
      rw [min_eq_right hh, min_eq_right (hh.trans (Nat.le_succ _))]

noncomputable def Menu.real (m : Menu ℚ) : Menu ℝ where
  count := m.count
  positive := m.positive
  grid := m.grid
  total := embed m.total
  origin := by simp [embed,m.origin]
  sorted := fun _ _ h => Rat.cast_le.mpr (m.sorted h)

variable [IsStrictOrderedRing K]

theorem cumulative_mono (g : Grid n) (w : ℕ → K) (hw : ∀ k < g.b n, 0 ≤ w k) :
    Monotone (cumulative g w) := by
  intro i j hij
  have hm := duration_mono g (min_le_min_right n hij) (min_le_right j n)
  have hn := duration_mono g (min_le_right j n) le_rfl
  exact sum_le_sum_of_subset_of_nonneg (range_mono hm)
    fun k hk _ => hw k ((mem_range.mp hk).trans_le hn)

def ofCalls (g : Grid n) (hn : 0 < n) (w : ℕ → K) (hw : ∀ k < g.b n, 0 ≤ w k) : Menu K :=
  ⟨n,hn,g,cumulative g w,cumulative_zero g w,cumulative_mono g w hw⟩

omit [IsStrictOrderedRing K] in
theorem table_eq (g : Grid n) (hn : 0 < n) (A : ℕ → K) (h₀ : A 0 = 0)
    (ha : ∀ i < n, A i ≤ A (i + 1)) (hi : i ≤ n) :
    (table g hn A h₀ ha).total i = A i := congrArg A (min_eq_left hi)

#print axioms duration_mono
#print axioms grouped_width
#print axioms cumulative_mono
#print axioms table_eq

end QuantumLearning.StopHull
