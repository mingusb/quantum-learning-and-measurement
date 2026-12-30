import StopBridgeFlat
import VectorGrowth
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}


variable {a : Counter p} {k j l : ℕ} {ks : List ℕ}

theorem ready_decreasing (p : ℕ) (h : (ks ++ [k]).Pairwise (· ≥ ·)) :
    Ready (counter p ks) (min p k) := by
  induction ks using List.reverseRecOn generalizing k with
  | nil => exact (initial_flat _ _).ready (min_le_left _ _)
  | append_singleton ks j ih =>
    obtain ⟨ht,_,hd⟩ := List.pairwise_append.mp h
    have hk : k ≤ j := hd j (by simp) k (by simp)
    rw [counter_last]
    exact (((ih ht).compress).ready (min_le_left _ _)).down
      (min_le_min le_rfl hk)

theorem flat_decreasing (p : ℕ) (h : (ks ++ [k]).Pairwise (· ≥ ·)) :
    Flat (counter p (ks ++ [k])) (min p k) := by
  rw [counter_last]
  exact (ready_decreasing p h).compress

theorem precision_flat (ha : Flat (counter p (ks ++ [k])) (min p k)) :
    precision p (ks ++ [k]) = advanceBound p (min p k) (precision p ks) := by
  rw [precision,counter_last,Counter.step_info,gain,ha.root_sum (min_le_left _ _),
    final_info,advanceBound,add_assoc]

theorem precision_decreasing (p : ℕ) (h : (ks ++ [k]).Pairwise (· ≥ ·)) :
    precision p (ks ++ [k]) = advanceBound p (min p k) (precision p ks) :=
  precision_flat (flat_decreasing _ h)

theorem flat_fixed (p k j : ℕ) : Flat (counter p (List.replicate j k)) (min p k) := by
  cases j with
  | zero => exact initial_flat _ _
  | succ j =>
    rw [List.replicate_succ']
    apply flat_decreasing
    rw [← List.replicate_succ',List.pairwise_replicate]
    exact Or.inr le_rfl

theorem precision_fixed (p k j : ℕ) :
    precision p (List.replicate j k) = f p (min p k) (j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hx := flat_fixed p k (j+1)
    rw [List.replicate_succ'] at hx ⊢
    rw [precision_flat hx,ih]
    rfl

theorem full_after_fixed (p k j : ℕ) (i : Fin p) :
    (counter p (List.replicate (j+1) k)).x i =
      if i.val < min p k then f p (min p k) (j+1) / (min p k : ℕ) else 0 := by
  rw [flat_fixed,List.replicate_succ',final_info,precision_fixed]

theorem descending_order (ks : List ℕ) :
    ∃ ls : List ℕ, ls.Perm ks ∧ ls.Pairwise (· ≥ ·) := by
  let order := fun a b : ℕ => decide (b ≤ a)
  have ht : ∀ a b c, order a b → order b c → order a c := by
    simp only [order,decide_eq_true_eq]
    omega
  have hh : ∀ a b, (order a b || order b a) = true := by
    simp only [order,Bool.or_eq_true,decide_eq_true_eq]
    omega
  refine ⟨ks.mergeSort order,List.mergeSort_perm _ _,?_⟩
  simpa only [order,decide_eq_true_eq,ge_iff_le] using List.pairwise_mergeSort ht hh ks

#print axioms flat_decreasing
#print axioms precision_decreasing
#print axioms precision_fixed
#print axioms full_after_fixed
#print axioms descending_order
end Phase.MemorySchedule
