import LearnBridgeEscapeModes
import Mathlib.Data.List.Sort

/-!
# Time ordering on the two sides of a receiver observable
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

abbrev Slot (ι : Type) := Bool × ι
abbrev Tag (ι : Type) := Option (Slot ι)

structure Stamp (ι : Type) where
  label : Tag ι
  date : ℝ

def clock (a : Tag ι) (t : ℝ) : ℝ :=
  match a with
  | none => t
  | some (false,_) => t - 2
  | some (true,_) => 2 - t

omit [Fintype ι] in
theorem clock_continuous (a : Tag ι) : Continuous (clock a) := by
  rcases a with _ | ⟨_|_,i⟩ <;> unfold clock <;> fun_prop

omit [Fintype ι] in
theorem clock_injective (a : Tag ι) : Function.Injective (clock a) := by
  rcases a with _ | ⟨_|_,i⟩ <;> intro x y h <;> simp only [clock] at h <;> linarith

def number (a : Tag ι) := (Fintype.equivFin (Tag ι) a).val

def Stamp.key (x : Stamp ι) := toLex (clock x.label x.date, number x.label)

theorem key_injective : Function.Injective (Stamp.key (ι := ι)) := by
  rintro ⟨a,t⟩ ⟨b,s⟩ h
  change toLex (clock a t, number a) = toLex (clock b s, number b) at h
  have he := congrArg ofLex h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have hab : a = b := (Fintype.equivFin _).injective (Fin.ext h₂)
  subst b
  rw [clock_injective _ h₁]

instance : LinearOrder (Stamp ι) := LinearOrder.lift' Stamp.key key_injective

def atTime (a : Slot ι) (t : ℝ) : Stamp ι := ⟨some a,t⟩

def middle (ι : Type) : Stamp ι := ⟨none,0⟩

def sorted (l : List (Stamp ι)) := l.insertionSort (· ≤ ·)

theorem sorted_perm {l r : List (Stamp ι)} (h : l.Perm r) : sorted l = sorted r :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
    (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)
    ((List.perm_insertionSort _ _).trans (h.trans (List.perm_insertionSort _ _).symm))

theorem sorted_length (l : List (Stamp ι)) : (sorted l).length = l.length :=
  List.length_insertionSort _ _

theorem earlier_right {z : ℝ × ℝ} (hz : z ∈ Dual.triangle 0 1) (a : Slot ι) (i : ι) :
    atTime a z.1 ≤ atTime (true,i) z.2 := by
  change (atTime a z.1).key ≤ (atTime (true,i) z.2).key
  apply Prod.Lex.toLex_le_toLex.mpr
  left
  have ht : z.1 < 1 := hz.1.1.2
  have hs : z.2 < z.1 := hz.2
  rcases a with ⟨_|_,j⟩ <;> simp only [atTime,clock] <;> linarith

theorem earlier_left {z : ℝ × ℝ} (hz : z ∈ Dual.triangle 0 1) (a : Slot ι) (i : ι) :
    atTime (false,i) z.2 ≤ atTime a z.1 := by
  change (atTime (false,i) z.2).key ≤ (atTime a z.1).key
  apply Prod.Lex.toLex_le_toLex.mpr
  left
  have ht : z.1 < 1 := hz.1.1.2
  have hs : z.2 < z.1 := hz.2
  rcases a with ⟨_|_,j⟩ <;> simp only [atTime,clock] <;> linarith

#print axioms sorted_perm
#print axioms earlier_right
#print axioms earlier_left

end Wick
end QuantumLearning.Stationary
