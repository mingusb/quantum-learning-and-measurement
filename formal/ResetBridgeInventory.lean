import StopTailSharp
import StopTailBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# A finite supply of distinct endpoints

The index j refers to the duration b(j+1). The first duration is
one call. The same law controls the root sum and the second moment.
-/

open Finset Filter Topology
noncomputable section
namespace QuantumLearning.ResetInventory

open StopTail


def length (m : ℕ) : ℕ := ⌊Real.sqrt m / (Real.log m)^6⌋₊

def attempts (m : ℕ) : ℕ := m / 4

structure Schedule where
  R : ℕ
  grid : Grid R
  q : ℕ → ℝ
  law : IsLaw R q
  first : grid.b 1 = 1
  H : ℝ
  signal : ∑ j ∈ range R, grid.width j * Real.sqrt (tail R q j) = H
  moment : grid.second q = H
  average : grid.mean q ≤ 2
  positive : 0 < H
  tail_formula : ∀ j < R, tail R q j = (1 / grid.height j)^2

structure Estimates (m : ℕ) (s : Schedule) : Prop where
  count : (s.R : ℝ) ≤ 4 * (Real.log m)^2
  last : s.grid.b s.R = length m
  lower : ∀ j < s.R, 1 / (16 * Real.log m * (length m : ℝ)^2) ≤ s.q j

structure Sequence where
  schedule : ℕ → Schedule
  estimates : ∀ᶠ m in atTop, Estimates m (schedule m)
  asymptotic : Tendsto (fun m => (schedule m).H / Real.log m) atTop (𝓝 (1/4))

variable {n : ℕ}

lemma reach_formula (g : Grid n) (h : g.b 1 = 1) {j : ℕ} (hj : j < n) :
    tail n (g.atom 0) j = (1/g.height j)^2 := by
  rw [g.atom_tail,Grid.ideal,ite_eq_left hj,
    show g.height 0 = 1 by simp [Grid.height,g.origin,h],add_zero,add_zero]

lemma expected (g : Grid n) (h : g.b 1 = 1) :
    g.mean (g.atom 0) ≤ 2 := by
  let f := fun j => if j = 0 then (2:ℝ) else 1/(g.b j : ℝ)
  have hf (j : ℕ) : 0 ≤ f j := by unfold f;split <;> positivity
  have hstep (j) (hj : j < n) :
      g.width j * tail n (g.atom 0) j ≤ f j - f (j+1) := by
    rw [reach_formula g h hj]
    by_cases hz : j = 0
    · norm_num [f,Grid.width,Grid.height,hz,h,g.origin]
    have hp : 0 < (g.b j : ℝ) := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
      exact Nat.cast_pos.mpr (Nat.zero_lt_of_lt (g.step k (by omega)))
    have hu : (g.b j : ℝ) < g.b (j+1) := Nat.cast_lt.mpr (g.step j hj)
    have hu' := hp.trans hu
    simp only [f,ite_eq_right hz,Nat.succ_ne_zero,ite_false]
    have he : 1/(g.b j : ℝ) - 1/g.b (j+1) = g.width j *
        (1/((g.b j : ℝ)*g.b (j+1))) := by
      unfold Grid.width
      field_simp
    rw [he,div_pow,one_pow]
    apply mul_le_mul_of_nonneg_left _ (g.width_pos hj).le
    exact one_div_le_one_div_of_le (by positivity) (by
      unfold Grid.height
      nlinarith [sq_nonneg (g.b j : ℝ),sq_nonneg (g.b (j+1) : ℝ)])
  rw [g.mean_eq]
  refine (sum_le_sum fun j hj => hstep j (mem_range.mp hj)).trans ?_
  rw [sum_range_sub']
  exact (sub_le_self _ (hf n)).trans_eq (by simp [f])

def ofGrid (g : Grid n) (h : g.b 1 = 1) (hn : 0 < n) : Schedule where
  R := n
  grid := g
  q := g.atom 0
  law := g.atom_law le_rfl hn
  first := h
  H := g.factor 0
  signal := by
    refine sum_congr rfl fun j hj => ?_
    have hp := g.height_pos (mem_range.mp hj)
    rw [reach_formula g h (mem_range.mp hj),Real.sqrt_sq (by positivity),
      Grid.weight,add_zero,mul_one_div]
  moment := by
    rw [g.second_eq]
    refine sum_congr rfl fun j hj => ?_
    have hp := g.height_pos (mem_range.mp hj)
    rw [reach_formula g h (mem_range.mp hj),Grid.weight,add_zero]
    field_simp
  average := expected g h
  positive := g.factor_pos le_rfl hn
  tail_formula := fun _ => reach_formula g h

end QuantumLearning.ResetInventory

#print axioms QuantumLearning.ResetInventory.expected
#print axioms QuantumLearning.ResetInventory.ofGrid
