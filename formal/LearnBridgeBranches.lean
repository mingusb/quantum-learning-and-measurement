import LearnBridgeOrderedRate

/-!
# Reindexing two chronological branches into matrix-product order
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n : ℕ} {T a δ : ℝ}

def orderIndex (q p : ℕ) : Fin q ⊕ Fin p ≃ Fin (q+p) :=
  (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv

theorem order_left (i : Fin q) :
    orderIndex q p (Sum.inl i) = i.castAdd p := rfl

theorem order_right (j : Fin p) :
    orderIndex q p (Sum.inr j) = j.rev.natAdd q := rfl

def splitTimes (q p : ℕ) : Times (q+p) ≃ᵐ Times q × Times p :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin q ⊕ Fin p => ℝ) (orderIndex q p).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))

theorem split_preserving (q p : ℕ) :
    MeasurePreserving (splitTimes q p) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin q ⊕ Fin p => ℝ)).comp
    (volume_measurePreserving_piCongrLeft _ (orderIndex q p).symm)

theorem split_value (x : Times (q+p)) (i : Fin q ⊕ Fin p) :
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) (orderIndex q p).symm x i =
      x (orderIndex q p i) := by
  simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ)
    (orderIndex q p).symm x (orderIndex q p i)

theorem split_left (x : Times (q+p)) (i : Fin q) :
    (splitTimes q p x).1 i = x (i.castAdd p) := split_value x (Sum.inl i)

theorem split_right (x : Times (q+p)) (i : Fin p) :
    (splitTimes q p x).2 i = x (i.rev.natAdd q) := split_value x (Sum.inr i)

def branchOrder (q p : ℕ) : Relations (q+p) := fun i j =>
  (∃ u v : Fin q, u < v ∧ i = u.castAdd p ∧ j = v.castAdd p) ∨
  (∃ u v : Fin p, u < v ∧ i = u.rev.natAdd q ∧ j = v.rev.natAdd q)

theorem branch_iff (x : Times (q+p)) :
    x ∈ allowed (branchOrder q p) ↔
      StrictMono (splitTimes q p x).1 ∧ StrictMono (splitTimes q p x).2 := by
  constructor
  · intro h
    constructor
    · intro i j hij
      rw [split_left, split_left]
      exact h _ _ (Or.inl ⟨i,j,hij,rfl,rfl⟩)
    · intro i j hij
      rw [split_right, split_right]
      exact h _ _ (Or.inr ⟨i,j,hij,rfl,rfl⟩)
  · rintro ⟨hl,hr⟩ i j (⟨u,v,huv,rfl,rfl⟩ | ⟨u,v,huv,rfl,rfl⟩)
    · simpa only [split_left] using hl huv
    · simpa only [split_right] using hr huv

theorem cube_iff (x : Times (q+p)) :
    x ∈ timeCube T (q+p) ↔
      (splitTimes q p x).1 ∈ timeCube T q ∧ (splitTimes q p x).2 ∈ timeCube T p := by
  simp only [timeCube, Set.mem_pi, Set.mem_univ, forall_const, split_left, split_right]
  constructor
  · exact fun h => ⟨fun i => h _, fun i => h _⟩
  · rintro ⟨hl,hr⟩ i
    obtain ⟨u, rfl⟩ := (orderIndex q p).surjective i
    cases u with
    | inl u => exact hl u
    | inr u => exact hr u

#print axioms split_preserving
#print axioms branch_iff

end QuantumLearning.Control
