import LearnBridgeCollisionIntegral

/-!
# Simultaneous sorting within two branches
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

abbrev Shuffles (q p : ℕ) := Perm q × Perm p

def permutePair (e : Shuffles q p) : Perm (q+p) :=
  (orderIndex q p).symm.trans ((Equiv.sumCongr e.1 e.2).trans (orderIndex q p))

theorem permute_index (e : Shuffles q p) (i : Fin q ⊕ Fin p) :
    permutePair e (orderIndex q p i) =
      orderIndex q p (Equiv.sumCongr e.1 e.2 i) := by simp [permutePair]

theorem permute_left (e : Shuffles q p) (x : Times (q+p)) :
    (splitTimes q p (reorder (permutePair e) x)).1 = reorder e.1 (splitTimes q p x).1 := by
  funext i
  rw [split_left, reorder_eval, reorder_eval, split_left, ← order_left,
    permute_index]
  rfl

theorem permute_right (e : Shuffles q p) (x : Times (q+p)) :
    (splitTimes q p (reorder (permutePair e) x)).2 = reorder e.2 (splitTimes q p x).2 := by
  funext i
  rw [split_right, reorder_eval, reorder_eval, split_right, ← order_right,
    permute_index]
  rfl

theorem permute_order (e : Shuffles q p) (x : Times (q+p)) :
    reorder (permutePair e) x ∈ allowed (branchOrder q p) ↔
      StrictMono (reorder e.1 (splitTimes q p x).1) ∧
      StrictMono (reorder e.2 (splitTimes q p x).2) := by
  rw [branch_iff,permute_left,permute_right]

theorem permute_disjoint {s : Set (Times (q+p))} (hs : s ⊆ allowed (branchOrder q p)) :
    (↑(univ : Finset (Shuffles q p)) : Set (Shuffles q p)).PairwiseDisjoint
      (fun e => reorder (permutePair e) ⁻¹' s) := by
  intro e _ f _ hne
  apply Set.disjoint_left.mpr
  intro x he hf
  have hu := (permute_order e x).mp (hs he)
  have hv := (permute_order f x).mp (hs hf)
  exact hne (Prod.ext (increasing_unique hu.1 hv.1) (increasing_unique hu.2 hv.2))

#print axioms permute_order
#print axioms permute_disjoint

end QuantumLearning.Control
