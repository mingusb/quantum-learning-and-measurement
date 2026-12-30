import StopBridgeDeclaredRisk
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Prices StopTail
variable {p : Ω → ℝ} {q : ι → ℝ} {f : Ω → ℝ} {B : Multiset ℕ}
  {flex : Bool} {ε : ℝ}

open ResetInventory
variable {s : Schedule}

namespace Carry
variable {i j : ℕ}


def r (s : Schedule) (i : ℕ) := 1 / s.grid.height i
def R (s : Schedule) (i : ℕ) := ∑ j ∈ range i, s.grid.width j * r s j
def terminal (s : Schedule) := s.R - 1
def tip (s : Schedule) := r s (terminal s)

theorem r_start (s : Schedule) : r s 0 = 1 := by
  simp [r,Grid.height,s.grid.origin,s.first]

theorem r_pos (hi : i < s.R) : 0 < r s i := one_div_pos.mpr (s.grid.height_pos hi)

theorem r_sq (hi : i < s.R) : (r s i)^2 = tail s.R s.q i := (s.tail_formula i hi).symm

theorem sqrt_tail (hi : i < s.R) : Real.sqrt (tail s.R s.q i) = r s i := by
  rw [← r_sq hi,Real.sqrt_sq (r_pos hi).le]

theorem t_lt (s : Schedule) : terminal s < s.R := Nat.sub_lt s.law.pos (by decide)

theorem t_end (s : Schedule) : terminal s + 1 = s.R := Nat.sub_add_cancel s.law.pos

theorem tip_pos (s : Schedule) : 0 < tip s := r_pos (t_lt s)

theorem last (s : Schedule) : StopFilter.Last s.R s.q (terminal s) := by
  refine ⟨s.law,t_lt s,?_,fun j hj => ?_⟩
  · rw [← r_sq (t_lt s)]
    exact pow_pos (tip_pos s) _
  have hu : s.R ≤ j := (t_end s).symm.trans_le hj
  rw [tail,Ico_eq_empty_of_le hu,sum_empty]

theorem tip_sq (s : Schedule) : (tip s)^2 = s.q (terminal s) :=
  (r_sq (t_lt s)).trans (last s).final_mass.symm

theorem R_zero (s : Schedule) : R s 0 = 0 := by simp [R]
theorem R_succ (s : Schedule) (i : ℕ) :
    R s (i+1) = R s i + s.grid.width i * r s i := sum_range_succ _ _

theorem R_total (s : Schedule) : R s s.R = s.H := by
  refine Eq.trans ?_ s.signal
  exact sum_congr rfl fun i hi => by rw [sqrt_tail (mem_range.mp hi)]

theorem R_nonneg (hi : i ≤ s.R) : 0 ≤ R s i :=
  sum_nonneg fun _ hj => mul_nonneg (s.grid.width_pos ((mem_range.mp hj).trans_le hi)).le
    (r_pos ((mem_range.mp hj).trans_le hi)).le

theorem R_bound (hi : i ≤ s.R) : R s i ≤ s.H := by
  rw [← R_total]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hi) fun j hj _ =>
    mul_nonneg (s.grid.width_pos (mem_range.mp hj)).le (r_pos (mem_range.mp hj)).le

theorem reached (h : Stage m s) (hi : i ≤ s.R) :
    (s.grid.b i : ℝ) ≤ length m := by
  cases i with
  | zero => rw [s.grid.origin]; exact_mod_cast Nat.zero_le _
  | succ i => exact_mod_cast (s.endpoint_le hi).trans_eq h.estimates.last

theorem width_le (h : Stage m s) (hi : i < s.R) :
    s.grid.width i ≤ length m :=
  (sub_le_self _ (Nat.cast_nonneg _)).trans (reached h hi)

theorem height_le (h : Stage m s) (hi : i < s.R) :
    s.grid.height i ≤ 2 * length m := by
  rw [Grid.height,two_mul]
  exact add_le_add (reached h hi) (reached h hi.le)

theorem width_sum (s : Schedule) (i : ℕ) :
    (s.grid.b i : ℝ) + s.grid.width i = s.grid.b (i+1) := by
  rw [Grid.width,add_sub_cancel]

#print axioms last
#print axioms tip_sq
#print axioms R_total
#print axioms height_le
end Carry
end QuantumLearning.StopBridge.Circle
