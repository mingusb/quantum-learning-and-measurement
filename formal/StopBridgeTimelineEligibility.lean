import StopBridgeTimelineValue
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge.Timeline
open StopHull StopTail Prices
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m n k i j : ℕ} {F : Set (List ℕ)} {t u : Tree} {d : Choices} {c : ℕ → Tree}
  {a : ℕ → Gate E} {v : E} {p q : ℕ → ℝ} {D : Finset ℕ}
open scoped Classical

def possible (m : ℕ) (F : Set (List ℕ)) : Finset ℕ :=
  (range (m+1)).filter fun i => (suffixes F i).Nonempty

theorem mem (h : Family m F) : i ∈ possible m F ↔ ∃ l, i :: l ∈ F := by
  constructor
  · exact fun hi => (mem_filter.mp hi).2
  intro hi
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h.child (i:=i) hi).2.1),hi⟩

theorem nonempty (h : Family m F) (hm : 0 < m) : (possible m F).Nonempty := by
  obtain ⟨l,hl⟩ := h.active
  cases l with
  | nil => exact False.elim (h.no_nil hm hl)
  | cons i l => exact ⟨i,(mem h).mpr ⟨l,hl⟩⟩

theorem suffix {d : Choices} {c : ℕ → Tree} (hi : i ∈ d.set) :
    suffixes (Prices.Tree.node d c).allowed i = (c i).allowed := by
  ext l
  exact (Tree.cons_allowed l).trans (and_iff_right hi)

theorem permitted (h : Family m (Prices.Tree.node d c).allowed) :
    possible m (Prices.Tree.node d c).allowed = d.set := by
  ext i
  rw [mem h]
  constructor
  · rintro ⟨l,hl⟩
    exact ((Tree.cons_allowed l).mp hl).1
  intro hi
  obtain ⟨l,hl⟩ := (c i).active
  exact ⟨l,(Tree.cons_allowed l).mpr ⟨hi,hl⟩⟩

def value (a : ℕ → Gate E) (k m : ℕ) (F : Set (List ℕ)) (v : E) :=
  if h : Family m F then (policy a k h).value v else 0

theorem installed (h : Family m F) (ht : t.allowed = F) :
    value a k m F v = (install a t k).value v := by
  rw [value,dite_eq_left h,policy_eq a k h ht]

theorem terminal (h : Family 0 F) : value a k 0 F v = 0 := by
  rw [installed h (t:=.endRun) (by rw [Tree.allowed,h.empty])]
  rfl

#print axioms permitted
#print axioms installed
#print axioms terminal
end QuantumLearning.StopBridge.Timeline
