import LearnBridgeContourMeasurable

/-!
# Joint parameter measurability survives sorting a finite word
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
variable {F : Type*} [TopologicalSpace F] {f : Y → List (Stamp ι) → F}

def RegularOn (f : Y → List (Stamp ι) → F) :=
  ∀ l : List (Timer ι Y), StronglyMeasurable (fun y => f y (read l y))

omit [Fintype ι] in
theorem RegularOn.cons (hf : RegularOn f) (a : Timer ι Y) :
    RegularOn (fun y l => f y (a.read y :: l)) := fun l => hf (a :: l)

theorem RegularOn.insert (hf : RegularOn f) (a : Timer ι Y) :
    RegularOn (fun y l => f y (l.orderedInsert (· ≤ ·) (a.read y))) := by
  classical
  intro l
  induction l generalizing f with
  | nil => exact hf [a]
  | cons b l ih =>
    have h₁ := hf (a :: b :: l)
    have h₂ := ih (hf.cons b)
    have h := @StronglyMeasurable.ite _ _ _ _ _ _ _ (fun y => inferInstanceAs (Decidable (a.read y ≤ b.read y))) (a.compare b) h₁ h₂
    simpa only [read,List.map_cons,List.orderedInsert_cons,apply_ite] using h

theorem RegularOn.ordered (hf : RegularOn f) :
    RegularOn (fun y l => f y (sorted l)) := by
  intro l
  induction l generalizing f with
  | nil => exact hf []
  | cons b l ih => exact ih (hf.insert b)

def Regular (f : List (Stamp ι) → ℂ) :=
  ∀ {Y : Type} [MeasurableSpace Y], RegularOn (fun _ : Y => f)

def Symmetric (f : List (Stamp ι) → ℂ) :=
  ∀ {l r : List (Stamp ι)}, l.Perm r → f l = f r

structure Tested (f : List (Stamp ι) → ℂ) (B : ℝ) : Prop where
  regular : Regular f
  symmetric : Symmetric f
  bounded : ∀ l, ‖f l‖ ≤ B

#print axioms RegularOn.insert
#print axioms RegularOn.ordered

end Wick
end QuantumLearning.Stationary
