import LearnBridgeLineHeisenberg

/-!
# Earlier dynamics encloses all later contour operators
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

namespace Lines
namespace Expansion

open Wick
variable {ι Y : Type} [MeasurableSpace Y] {i : ι} {q t s a b B C : ℝ}
  {f g : List (Stamp ι) → ℂ} {c d : ℝ → ℝ} {k r : ℕ} {l : List (Stamp ι)}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Series (bound bound_sum)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : ℝ → Op H} {G : ℝ}

def Ahead (q : ℝ) (l : List (Stamp ι)) :=
  ∀ u ∈ l, ∃ x t, t ∈ Set.Ico q 1 ∧ u = atTime x t

theorem Ahead.cons (h : Ahead q l) (ht : t ∈ Set.Ico 0 q) (hq : q ≤ 1)
    (x : Slot ι) : Ahead t (atTime x t :: l) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact ⟨x,t,⟨le_rfl,ht.2.trans_le hq⟩,rfl⟩
  obtain ⟨a,s,hs,rfl⟩ := h u hu
  exact ⟨a,s,⟨ht.2.le.trans hs.1,hs.2⟩,rfl⟩

open Wick.Receiver (stock)
variable [Fintype ι] (R : Receiver ι H G)

theorem Ahead.bounds (h : Ahead q l) (ht : t ∈ Set.Ico 0 q)
    (hq : q ≤ 1) (i : ι) (u : Stamp ι) (hu : u ∈ stock l) :
    atTime (false,i) t ≤ u ∧ u ≤ atTime (true,i) t := by
  have hm : u ∈ l ++ [middle ι] := (List.mem_insertionSort _).mp hu
  rcases List.mem_append.mp hm with hv | hv
  · obtain ⟨x,s,hs,rfl⟩ := h u hv
    have hz : (s,t) ∈ Dual.triangle 0 1 :=
      ⟨⟨⟨ht.1.trans (ht.2.le.trans hs.1),hs.2⟩,⟨ht.1,ht.2.trans_le hq⟩⟩,ht.2.trans_le hs.1⟩
    exact ⟨earlier_left hz x i,earlier_right hz x i⟩
  rw [List.mem_singleton.mp hv]
  have hh := ht.2.trans_le hq
  constructor
  · change (atTime (false,i) t).key ≤ (middle ι).key
    exact Prod.Lex.toLex_le_toLex.mpr (Or.inl (by change t-2 < 0; linarith))
  change (middle ι).key ≤ (atTime (true,i) t).key
  exact Prod.Lex.toLex_le_toLex.mpr (Or.inl (by change 0 < 2-t; linarith))

theorem Ahead.left (h : Ahead q l) (ht : t ∈ Set.Ico 0 q) (hq : q ≤ 1) (i : ι) :
    stock (atTime (false,i) t :: l) = atTime (false,i) t :: stock l := by
  have he : (atTime (false,i) t :: l ++ [middle ι]).Perm
      (atTime (false,i) t :: stock l) := (List.perm_insertionSort _ _).symm.cons _
  rw [stock,sorted_perm he]
  exact List.Pairwise.insertionSort_eq (List.pairwise_cons.mpr
    ⟨fun u hu => (h.bounds ht hq i u hu).1,List.pairwise_insertionSort _ _⟩)

theorem Ahead.right (h : Ahead q l) (ht : t ∈ Set.Ico 0 q) (hq : q ≤ 1) (i : ι) :
    stock (atTime (true,i) t :: l) = stock l ++ [atTime (true,i) t] := by
  have he : (atTime (true,i) t :: l ++ [middle ι]).Perm
      (stock l ++ [atTime (true,i) t]) :=
    ((List.perm_insertionSort _ _).symm.cons _).trans (List.perm_append_comm
      (l₁ := [atTime (true,i) t]) (l₂ := stock l))
  rw [stock,sorted_perm he]
  refine List.Pairwise.insertionSort_eq (List.pairwise_append.mpr
    ⟨List.pairwise_insertionSort _ _,by simp,?_⟩)
  intro u hu v hv
  rw [List.mem_singleton.mp hv]
  exact (h.bounds ht hq i u hu).2

#print axioms Ahead.left
#print axioms Ahead.right

end Expansion
end Lines
end QuantumLearning.Stationary
