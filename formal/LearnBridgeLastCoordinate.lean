import LearnBridgeRepresentativeRate

/-!
# Transferring the latest time between chronological branches
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}
namespace LastTime

abbrev snoc {D : Type*} (x : Fin n → D) (t : D) : Fin (n+1) → D :=
  Fin.snoc (α := fun _ => D) x t

def join (n : ℕ) : ℝ × Times n ≃ᵐ Times (n+1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm

theorem join_preserving (n : ℕ) : MeasurePreserving (join n) volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm _

theorem join_apply (t : ℝ) (x : Times n) : join n (t,x) = snoc x t := by
  rw [join, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_last,
    Fin.snocEquiv_apply]

def left (q p : ℕ) : ℝ × (Times q × Times p) ≃ᵐ Times (q+1) × Times p :=
  MeasurableEquiv.prodAssoc.symm.trans ((join q).prodCongr (MeasurableEquiv.refl _))

def right (q p : ℕ) : ℝ × (Times q × Times p) ≃ᵐ Times q × Times (p+1) :=
  ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm).trans
    ((left p q).trans MeasurableEquiv.prodComm)

theorem left_preserving (q p : ℕ) : MeasurePreserving (left q p) volume volume :=
  ((join_preserving q).prod (MeasurePreserving.id volume)).comp
    (volume_preserving_prodAssoc.symm MeasurableEquiv.prodAssoc)

theorem right_preserving (q p : ℕ) : MeasurePreserving (right q p) volume volume :=
  (Measure.measurePreserving_swap.comp (left_preserving p q)).comp
    ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap)

theorem left_apply (t : ℝ) (x : Times q) (y : Times p) :
    left q p (t,x,y) = (snoc x t,y) :=
  congrArg (fun z => (z,y)) (join_apply t x)

theorem right_apply (t : ℝ) (x : Times q) (y : Times p) :
    right q p (t,x,y) = (x,snoc y t) :=
  congrArg (fun z => (x,z)) (join_apply t y)

#print axioms left_preserving
#print axioms right_preserving

end LastTime
end QuantumLearning.Control
