import BlockRouting

/-!
# Private memories and remaining ports

A stage identifies the next input and the rest of one specimen's turns.
The private state of the open specimens is indexed by a heterogeneous
product. Reordering this product is only a permutation of whole specimens.
Adjacent switches at arbitrary depths allow any next specimen to be selected.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

variable {B P M N A T C R : Type u}
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype C] [DecidableEq C] [Nonempty C] [Fintype R] [DecidableEq R]

/-- T is the specimen's current private register. P is its eventual input
to the last operation, with the earlier registers already included. -/
inductive Stage (P : Type u) : Type u → Type (u + 1)
  | last {T : Type u} (A : Type u) [Fintype A] [DecidableEq A] [Nonempty A] (pack : T × A ≃ P) :
      Stage P T
  | more {T : Type u} (A C : Type u) [Fintype A] [DecidableEq A] [Nonempty A]
      [Fintype C] [DecidableEq C] [Nonempty C] (next : Stage P ((T × A) × C)) :
      Stage P T

def Stage.turns : {T : Type u} → Stage P T → ℕ
  | _, @Stage.last _ _ _ _ _ _ _ => 1
  | _, @Stage.more _ _ _ _ _ _ _ _ _ _ next => next.turns + 1

def Earlier.length : {T : Type u} → [Fintype T] → [DecidableEq T] → [Nonempty T] →
    Earlier T → ℕ
  | _, _, _, _, .nil => 0
  | _, _, _, _, @Earlier.turn _ _ _ _ pre _ _ _ _ _ _ _ _ => pre.length + 1

/-- Read the ordinary port sequence from first to last. -/
def Earlier.prepend : {T : Type u} → [Fintype T] → [DecidableEq T] → [Nonempty T] →
    Earlier T → Stage P T → Stage P PUnit.{u+1}
  | _, _, _, _, .nil, rest => rest
  | _, _, _, _, @Earlier.turn _ _ _ _ pre A C _ _ _ _ _ _, rest =>
    pre.prepend (.more A C rest)

def Earlier.start (pre : Earlier T) (A : Type u) [Fintype A] [DecidableEq A] [Nonempty A] :
    Stage (T × A) PUnit.{u+1} := pre.prepend (.last A (Equiv.refl _))

omit [Fintype P] [DecidableEq P] [Nonempty P] in
theorem Earlier.prepend_turns (pre : Earlier T) (rest : Stage P T) :
    (pre.prepend rest).turns = pre.length + rest.turns := by
  induction pre with
  | nil => simp [Earlier.length, Earlier.prepend]
  | turn prev A C ih =>
    rw [Earlier.prepend, ih, Earlier.length, Stage.turns]
    omega

theorem Earlier.start_turns (pre : Earlier T) (A : Type u) [Fintype A] [DecidableEq A]
    [Nonempty A] : (pre.start A).turns = pre.length + 1 := by
  rw [Earlier.start, pre.prepend_turns, Stage.turns]

/-- All open specimens. Only their individual private registers are in M. -/
inductive Pending (P : Type u) : Type u → Type (u + 1)
  | empty : Pending P PUnit.{u+1}
  | push {T M : Type u} (first : Stage P T) (rest : Pending P M) : Pending P (T × M)

def Pending.count : {M : Type u} → Pending P M → ℕ
  | _, .empty => 0
  | _, .push _ rest => rest.count + 1

def Pending.turns : {M : Type u} → Pending P M → ℕ
  | _, .empty => 0
  | _, .push first rest => first.turns + rest.turns

def swapHead (T U M : Type u) : (T × U × M) ≃ (U × T × M) where
  toFun z := (z.2.1, z.1, z.2.2)
  invFun z := (z.2.1, z.1, z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- An adjacent switch after an arbitrary number of untouched specimens. -/
inductive Switch {P : Type u} : {M N : Type u} → Pending P M → Pending P N → (M ≃ N) → Prop
  | front {T U M : Type u} (a : Stage P T) (b : Stage P U) (rest : Pending P M) :
      Switch (.push a (.push b rest)) (.push b (.push a rest))
        (swapHead T U M)
  | deeper {T M N : Type u} (a : Stage P T) {x : Pending P M} {y : Pending P N}
      {e : M ≃ N} (h : Switch x y e) :
      Switch (.push a x) (.push a y) (Equiv.prodCongr (Equiv.refl T) e)

omit [Fintype P] [DecidableEq P] [Nonempty P] [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] in
theorem Switch.sizes {x : Pending P M} {y : Pending P N} {e : M ≃ N} (h : Switch x y e) :
    x.count = y.count ∧ x.turns = y.turns := by
  induction h with
  | front a b rest => simp [Pending.count, Pending.turns, Nat.add_left_comm]
  | deeper a h ih => simp [Pending.count, Pending.turns, ih.1, ih.2]

end Last

#print axioms Last.Earlier.start_turns
#print axioms Last.Switch.sizes

end QuantumLearning.Block

