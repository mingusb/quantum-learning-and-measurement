import StopBridgeGood

/-!
# Spending a fixed multiset of lengths on every possible record

The input word is a coupling with unrestricted attempts. Each decision
to continue uses only the remaining reserve, before reading the next
word symbol. On exhaustion the remaining blocks are put in a fixed order.
-/

open Finset Filter Topology
noncomputable section
namespace QuantumLearning.ResetInventory
open StopTail


namespace Deck
variable {k : ℕ}

def blocks (q : Fin k → ℕ) : List (Fin k) :=
  (List.finRange k).flatMap fun j => List.replicate (q j) j

theorem counts (q : Fin k → ℕ) (j : Fin k) : (blocks q).count j = q j := by
  rw [blocks,List.count_flatMap,← List.ofFn_id,List.map_ofFn,List.sum_ofFn]
  simp [List.count_replicate]

theorem total (q : Fin k → ℕ) (f : Fin k → ℕ) :
    ((blocks q).map f).sum = ∑ j, q j * f j := by
  have he (l : List (Fin k)) : (l.map f).sum = ∑ j, l.count j * f j := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.count_cons,add_mul,
        sum_add_distrib,beq_iff_eq,ite_mul,one_mul,zero_mul]
      simp [add_comm]
  rw [he]
  simp only [counts]

def consume (q : Fin k → ℕ) (i j : Fin k) := if i = j then q j - 1 else q j

def run (q : Fin k → ℕ) : List (Fin k) → List (Fin k)
  | [] => blocks q
  | i :: l => if ∀ j, 0 < q j then i :: run (consume q i) l else blocks q

def used (q : Fin k → ℕ) : List (Fin k) → ℕ
  | [] => 0
  | i :: l => if ∀ j, 0 < q j then used (consume q i) l + 1 else 0

theorem permutation (q : Fin k → ℕ) (l : List (Fin k)) : (run q l).Perm (blocks q) := by
  induction l generalizing q with
  | nil => simp [run]
  | cons i l ih =>
    rw [run]
    split
    · rename_i h
      refine List.perm_iff_count.mpr fun j => ?_
      rw [List.count_cons, List.perm_iff_count.mp (ih (consume q i)) j,counts,counts]
      by_cases hi : i = j
      · simpa [consume,hi] using Nat.sub_add_cancel (h j)
      · simp [consume,hi]
    · exact .refl _

theorem enough (q : Fin k → ℕ) (l : List (Fin k)) (h : ∀ j, l.count j < q j) :
    used q l = l.length ∧ l <+: run q l := by
  induction l generalizing q with
  | nil => simp [used]
  | cons i l ih =>
    have ha (j) : 0 < q j := Nat.zero_lt_of_lt (h j)
    have hs (j) : l.count j < consume q i j := by
      by_cases hi : i = j
      · subst j
        have hh := h i
        rw [List.count_cons_self] at hh
        rw [consume,ite_eq_left rfl]
        omega
      · simpa [List.count_cons,consume,hi] using h j
    obtain ⟨hu,t,ht⟩ := ih (consume q i) hs
    rw [used,run,ite_eq_left ha,ite_eq_left ha,hu,List.length_cons]
    exact ⟨rfl,t,by rw [List.cons_append,ht]⟩

theorem lower (q : Fin k → ℕ) (l : List (Fin k)) :
    used q l ≤ l.length := by
  induction l generalizing q with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [used,List.length_cons]
    split
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.zero_le _

#print axioms counts
#print axioms total
#print axioms permutation
#print axioms enough
end Deck
end QuantumLearning.ResetInventory
