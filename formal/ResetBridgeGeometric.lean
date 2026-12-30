import ResetBridgeLog

/-!
# The integer endpoint construction

Use the prescribed ceiling step, stopping at the first crossing
and clipping just that endpoint to the desired length.
-/

open Finset Filter Topology
noncomputable section
namespace QuantumLearning.ResetInventory

open StopTail

namespace Geometric

variable {M : ℝ} {L n : ℕ} {g : Grid n}


def raw (M : ℝ) : ℕ → ℕ
  | 0 => 0
  | j+1 => raw M j + max 1 ⌈(raw M j : ℝ)/M⌉₊

theorem strict (M : ℝ) (i : ℕ) : raw M i < raw M (i+1) := by
  rw [raw]
  omega

theorem self_le (M : ℝ) (i : ℕ) : i ≤ raw M i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ j ih => exact (ih.trans_lt (strict M j))

theorem reaches (M : ℝ) (L : ℕ) : ∃ i, L ≤ raw M i := ⟨L,self_le M L⟩

def count (M : ℝ) (L : ℕ) := Nat.find (reaches M L)

theorem before {i : ℕ} (hi : i < count M L) : raw M i < L :=
  lt_of_not_ge (Nat.find_min (reaches M L) hi)

theorem count_pos (M : ℝ) (hL : 0 < L) : 0 < count M L := by
  by_contra! h
  have ht : L ≤ raw M (count M L) := Nat.find_spec (reaches M L)
  rw [Nat.eq_zero_of_le_zero h,raw] at ht
  exact hL.not_ge ht

def grid (M : ℝ) (L : ℕ) : Grid (count M L) where
  b := fun i => min L (raw M i)
  origin := by simp [raw]
  step := fun j hj => by
    have h := before hj
    rw [min_eq_right h.le]
    exact lt_min h (strict _ _)

theorem first (M : ℝ) (hL : 0 < L) : (grid M L).b 1 = 1 := by
  simpa [grid,raw] using (show 1 ≤ L from hL)

theorem last (M : ℝ) (L : ℕ) : (grid M L).b (count M L) = L :=
  min_eq_left (Nat.find_spec (reaches M L))

theorem formula (M : ℝ) {i : ℕ} (hi : i < count M L) :
    (grid M L).b (i+1) = min L ((grid M L).b i +
      max 1 ⌈((grid M L).b i : ℝ)/M⌉₊) := by
  have he : (grid M L).b i = raw M i := min_eq_right (before hi).le
  rw [he]
  exact congrArg (min L) (raw.eq_2 M i)

theorem exact_step (hm : 0 < M) {i : ℕ} (hi : i+1 < count M L) :
    ((grid M L).b (i+1) : ℝ) ≤ (M+1)*(grid M L).width i := by
  have he : (grid M L).b i = raw M i := min_eq_right (before (Nat.lt_of_succ_lt hi)).le
  have he' : (grid M L).b (i+1) = raw M (i+1) := min_eq_right (before hi).le
  have h := Nat.le_ceil ((raw M i : ℝ)/M)
  have h1 : (raw M i : ℝ)/M ≤ (max 1 ⌈(raw M i : ℝ)/M⌉₊ : ℕ) :=
    h.trans (Nat.cast_le.mpr (le_max_right _ _))
  rw [Grid.width,he',he,raw,Nat.cast_add]
  linarith only [(div_le_iff₀ hm).mp h1]

theorem ceiling_step (hm : 0 < M) {i : ℕ} (hi : i < count M L) :
    M*(grid M L).width i ≤ ((grid M L).b i : ℝ) + M := by
  let a := ((grid M L).b i : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hc : (max 1 ⌈a/M⌉₊ : ℕ) ≤ a/M + (1:ℝ) := by
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (le_add_of_nonneg_left (div_nonneg ha hm.le))
      (Nat.ceil_lt_add_one (div_nonneg ha hm.le)).le
  have h : ((grid M L).b (i+1) : ℝ) ≤ a+(a/M+1) := by
    rw [formula M hi]
    refine (Nat.cast_le.mpr (min_le_right _ _)).trans ?_
    rw [Nat.cast_add]
    exact add_le_add le_rfl hc
  have h' : (grid M L).width i ≤ a/M+1 := sub_le_iff_le_add'.mpr h
  exact (mul_le_mul_of_nonneg_left h' hm.le).trans_eq (by rw [mul_add,mul_div_cancel₀ _ hm.ne',
    mul_one])

def supply (M : ℝ) (hL : 0 < L) : Schedule :=
  ofGrid (grid M L) (first M hL) (count_pos _ hL)

end Geometric
end QuantumLearning.ResetInventory

#print axioms QuantumLearning.ResetInventory.Geometric.formula
#print axioms QuantumLearning.ResetInventory.Geometric.exact_step
#print axioms QuantumLearning.ResetInventory.Geometric.ceiling_step
