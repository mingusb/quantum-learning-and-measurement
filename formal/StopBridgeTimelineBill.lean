import StopBridgeTimelineAtom
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge.Timeline
open StopHull StopTail Prices
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m n k i j : ℕ} {F : Set (List ℕ)} {t u : Tree} {d : Choices} {c : ℕ → Tree}
  {a : ℕ → Gate E} {v : E} {p q : ℕ → ℝ} {D : Finset ℕ}
variable {l r : List ℕ}
open MeasurablePolicy.Secant.Menu (Available CompactMenus)
open MeasurablePolicy.Secant.Menu.Ordered.Feed (Realizable laboratory)
variable [FiniteDimensional ℝ E] {b : ℕ → Menu E} {g : E →L[ℝ] ℝ}
def charge (b : ℕ → Menu E) (k m : ℕ) (F : Set (List ℕ)) (v : E) (i : ℕ) :=
  (∑ j ∈ range i, (b (k+j)).width v) ^ 2 +
    preset b (k+i) (m-i) (suffixes F i) v

theorem first (h : Family m F) (hm : 0 < m) :
    IsGreatest (charge b k m F v '' possible m F) (preset b k m F v) := by
  have hb := best b k v h
  constructor
  · obtain ⟨l,hl,he⟩ := hb.1
    cases l with
    | nil => exact (h.no_nil hm hl).elim
    | cons i l =>
      have hs : l ∈ suffixes F i := hl
      have hc := best b (k+i) v (h.child ⟨l,hs⟩).2.2
      refine ⟨i,(mem h).mpr ⟨l,hl⟩,le_antisymm ?_ ?_⟩
      · obtain ⟨r,hr,hh⟩ := hc.1
        rw [charge,← hh]
        exact hb.2 ⟨i::r,hr,rfl⟩
      rw [← he,cost,charge]
      exact add_le_add le_rfl (hc.2 ⟨l,hs,rfl⟩)
  rintro _ ⟨i,hi,rfl⟩
  have hc := best b (k+i) v (h.child (i:=i) ((mem h).mp hi)).2.2
  obtain ⟨l,hl,he⟩ := hc.1
  rw [charge,← he]
  exact hb.2 ⟨i::l,hl,rfl⟩

theorem completed (h : Family 0 F) : preset b k 0 F v = 0 := by
  obtain ⟨l,hl,he⟩ := (best b k v h).1
  rw [h.empty] at hl
  rw [← he,show l = [] from hl,cost]

#print axioms first
#print axioms completed
end QuantumLearning.StopBridge.Timeline
