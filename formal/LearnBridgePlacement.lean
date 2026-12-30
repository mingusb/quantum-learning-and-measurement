import LearnBridgeSchedule

/-!
# Interleaving the two branches in laboratory time
-/

open MeasureTheory
noncomputable section
namespace QuantumLearning.Control.Probe

open Mesh ProductTest

variable {n p q m : ℕ} {r : Cells n m}
  {s : Fin n → Bool} {xs : List (Fin n)}

def side (q p : ℕ) (i : Fin (q+p)) := decide (q ≤ i.val)

theorem earlier_left {i j : Fin (q+p)} (h : j < i) (hi : i.val < q) :
    branchOrder q p j i := by
  have hj : j.val < q := by omega
  exact Or.inl ⟨⟨j.val,hj⟩, ⟨i.val,hi⟩, h, rfl, rfl⟩

theorem earlier_right {i j : Fin (q+p)} (h : i < j) (hi : q ≤ i.val) :
    branchOrder q p j i := by
  let u : Fin p := ⟨j.val-q, by omega⟩
  let v : Fin p := ⟨i.val-q, by omega⟩
  have hv : v < u := by simp only [u,v,Fin.lt_def]; omega
  refine Or.inr ⟨u.rev, v.rev, Fin.rev_lt_rev.mpr hv, ?_, ?_⟩
  · ext
    simp [u]
    omega
  ext
  simp [v]
  omega

theorem branch_compatible {r : Cells (q+p) m} (ho : Ordered (branchOrder q p) r) :
    Compatible (side q p) r := by
  intro i j hij
  unfold side
  split
  next hi =>
    exact le_of_not_gt fun h => (ho _ _ (earlier_right h (of_decide_eq_true hi))).not_ge hij
  next hi =>
    exact le_of_not_gt fun h => (ho _ _ (earlier_left h
      (lt_of_not_ge (by simpa using hi)))).not_ge hij

theorem branch_placement {r : Cells (q+p) m} (ho : Ordered (branchOrder q p) r) :
    arrange (side q p) (schedule r) = inputs (q+p) :=
  arrange_schedule (branch_compatible ho)

#print axioms branch_placement

end QuantumLearning.Control.Probe
