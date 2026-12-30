import StopBridgeIdealError
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Prices StopTail
variable {p : Ω → ℝ} {q : ι → ℝ} {f : Ω → ℝ} {B : Multiset ℕ}
  {flex : Bool} {ε : ℝ}

open ResetInventory
variable {s : Schedule}

namespace Carry
variable {i j : ℕ}

variable {v : Fin s.R → ℕ}

theorem stock_cons (hv : ∀ i, 0 < v i) (i : Fin s.R) :
    reserveStock s v = duration s.grid i ::ₘ reserveStock s (Deck.consume v i) := by
  have hh := (Deck.permutation v [i]).symm.map s.duration
  rw [Deck.run,ite_eq_left hv,Deck.run,List.map_cons] at hh
  exact Multiset.coe_eq_coe.mpr hh

theorem stock_allowed (hv : ∀ i, 0 < v i) :
    Allowed true (reserveStock s v) s.grid := by
  refine ⟨fun i => ?_,by simp⟩
  rw [stock_cons hv i]
  exact Multiset.mem_cons_self _ _

theorem stock_erase (hv : ∀ i, 0 < v i) (i : Fin s.R) :
    (reserveStock s v).erase (duration s.grid i) = reserveStock s (Deck.consume v i) := by
  rw [stock_cons hv i,Multiset.erase_cons_head]

def digits (ω : Trial s n) : Word n s.R := fun i => (ω i).1

def takeOr (v : Fin s.R → ℕ) (z : Ω) (F : Trial s n → Ω) (ω : Trial s n) :=
  if Deck.used v (List.ofFn (digits ω)) = n then F ω else z

def prepend (i : Record s) (ω : Trial s n) : Trial s (n+1) :=
  Fin.cons (α := fun _ => Record s) i ω

theorem digits_cons (i : Record s) (ω : Trial s n) :
    List.ofFn (digits (prepend i ω)) = i.1 :: List.ofFn (digits ω) := by
  simp [List.ofFn_succ,digits,prepend]
  rfl

omit [Fintype Ω] in
theorem takeOr_start (v : Fin s.R → ℕ) (z : Ω) (F : Trial s 0 → Ω) (ω : Trial s 0) :
    takeOr v z F ω = F Fin.elim0 := by
  rw [takeOr,List.ofFn_zero,Deck.used,ite_eq_left rfl]
  exact congrArg F (Subsingleton.elim _ _)

omit [Fintype Ω] in
theorem takeOr_skip (hv : ¬ ∀ i, 0 < v i) (z : Ω)
    (F : Trial s (n+1) → Ω) (ω : Trial s (n+1)) :
    takeOr v z F ω = z := by
  rw [takeOr,List.ofFn_succ,Deck.used,ite_eq_right hv,ite_eq_right (Nat.zero_ne_add_one n)]

omit [Fintype Ω] in
theorem takeOr_cons (hv : ∀ i, 0 < v i) (z : Ω)
    (F : Trial s (n+1) → Ω) (i : Record s) (ω : Trial s n) :
    takeOr v z F (prepend i ω) =
      takeOr (Deck.consume v i.1) z (fun w => F (prepend i w)) ω := by
  simp only [takeOr,digits_cons,Deck.used,ite_eq_left hv,Nat.succ.injEq]

#print axioms stock_erase
#print axioms takeOr_cons
#print axioms takeOr_skip
end Carry
end QuantumLearning.StopBridge.Circle
