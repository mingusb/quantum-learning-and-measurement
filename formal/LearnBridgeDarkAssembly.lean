import LearnBridgeDarkFamily

/-!
# Predetermined records and arbitrary later handling of their outcomes
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

namespace Fleet

open Info ProductTest Samples
open scoped Classical

variable {Z X Y W A I J O : Type} {S : Menu Z} {k r m N : ℕ}
variable [Fintype I] [DecidableEq I] {U V : I → Type} [∀ i, Fintype (U i)]
open Function

namespace Routine

theorem family (v : ∀ i, U i)
    (P : ∀ i, Z → Law (U i)) (cost : ∀ i, U i → ℕ)
    (h : ∀ i, Routine S (r+1) (fun z f => (P i z).avg fun x => f x (cost i x))) :
    Routine S (r+1) (fun z f => (independent (fun i => P i z)).avg fun w =>
      f w (∑ i, cost i (w i))) :=
  (Shared.family v P (fun (_ : Unit) _ x => x) (fun _ => cost)
    (fun i => Shared.fixed (h i))).run ()

theorem stocks (v : ∀ i, U i)
    (P : ∀ i, Z → Law (U i)) (count : I → ℕ)
    (h : ∀ i, Routine S 1 (fun z f => (P i z).avg fun x => f x (count i))) :
    Routine S 1 (fun z f => (independent (fun i => P i z)).avg fun w =>
      f w (∑ i, count i)) :=
  family v P (fun i _ => count i) h

theorem bits [Fintype J] [dJ : DecidableEq J] (P : J → Z → Law Bool)
    (h : ∀ i, S Bool (P i)) :
    Routine S 1 (fun z f => (independent (Y := fun _ : J => Bool)
      (fun i => P i z)).avg fun w => f w (Fintype.card J)) := by
  let D : Schedule S := ⟨J,inferInstance,P,h⟩
  have hd : dJ = fun a b : J => Classical.propDecidable (a=b) := Subsingleton.elim _ _
  subst dJ
  exact wait D (fun w => ret w) (fun w => now w)

theorem inspect [Fintype X] {P : Z → Law X} {count : X → ℕ}
    (h : Routine S 1 (fun z f => (P z).avg fun x => f x (count x)))
    (Q : A → X → Eval Z Y)
    (hq : ∀ a x, Routine S r (Q a x)) :
    Shared S r (fun a z f => (P z).avg fun x =>
      Q a x z (fun y n => f y (count x + n))) := by
  obtain ⟨D,g,he⟩ := h.one
  refine ⟨D,fun a w => Q a (g w),fun a w => hq _ _, fun a => ?_⟩
  funext z f
  have hh := congrFun (congrFun he z) (fun x k => Q a x z (fun y n => f y (k+n)))
  exact hh

theorem next [Fintype X] {P : Z → Law X} {count : X → ℕ}
    (h : Routine S 1 (fun z f => (P z).avg fun x => f x (count x)))
    (Q : X → Eval Z Y) (hq : ∀ x, Routine S r (Q x)) :
    Routine S (r+1) (fun z f => (P z).avg fun x => Q x z (fun y n => f y (count x + n))) :=
  (h.inspect (fun (_ : Unit) => Q) (fun _ => hq)).run ()

#print axioms family
#print axioms inspect
#print axioms bits

end Routine
end Fleet
end QuantumLearning.Stationary
