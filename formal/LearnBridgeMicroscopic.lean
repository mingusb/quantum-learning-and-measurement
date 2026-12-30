import LearnBridgeBranches

/-!
# Microscopic couplings and vectors with time-ordered field insertions
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n : ℕ} {T a δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Letters (n : ℕ) := Fin n → Fin 3

structure Bath (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (a : ℝ) where
  e : E
  unit : ‖e‖ = 1
  field : Fin 3 → ℝ → E →L[ℂ] E
  hermitian : ∀ j t u v, inner ℂ (field j t u) v = inner ℂ u (field j t v)
  bochner : ∀ j, StronglyMeasurable (field j)
  bound : ∀ j t, ‖field j t‖ ≤ a

namespace Bath

variable (M : Bath E a)

def couplings (J : Letters n) : TimeOps n E := fun i => M.field (J i)

theorem couplings_limited (J : Letters n) : Limited (M.couplings J) a :=
  fun i => M.bound (J i)

theorem couplings_strong (J : Letters n) : StrongOps (M.couplings J) := by
  intro i v
  have hc : Continuous (fun A : E →L[ℂ] E => A v) := by fun_prop
  exact hc.comp_stronglyMeasurable (M.bochner (J i))

def insertions (J : Letters n) (t : Times n) :=
  List.ofFn fun i => M.field (J i) (t i)

def evolve (J : Letters n) (t : Times n) : E :=
  (M.insertions J t).foldl (fun v A => A v) M.e

def moment (K : Letters q) (J : Letters p) (x : Times q × Times p) :=
  inner ℂ (M.evolve K x.1) (M.evolve J x.2)

theorem ofFn_act (J : Letters n) (t : Times n) (w : E) :
    act (M.couplings J) w t =
      (M.insertions J t).foldr (fun A v => A v) w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [act, insertions, List.ofFn_succ, List.foldr_cons]
    exact congrArg (M.field (J 0) (t 0)) (ih (Fin.tail J) (Fin.tail t))

theorem transfer (J : Letters n) (t : Times n) (u v : E) :
    inner ℂ u ((M.insertions J t).foldr (fun A w => A w) v) =
      inner ℂ ((M.insertions J t).foldl (fun w A => A w) u) v := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    unfold insertions
    rw [List.ofFn_succ, List.foldr_cons, List.foldl_cons, ← M.hermitian]
    exact ih (Fin.tail J) (Fin.tail t) _

end Bath

theorem reverse_ofFn {α : Type*} (f : Fin n → α) :
    List.ofFn (fun i => f i.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem
  · simp
  intro i h₁ h₂
  rw [List.getElem_ofFn, List.getElem_reverse, List.getElem_ofFn]
  congr 1
  ext
  simp
  omega

#print axioms Bath.couplings_strong
#print axioms Bath.transfer
#print axioms reverse_ofFn

end QuantumLearning.Control
