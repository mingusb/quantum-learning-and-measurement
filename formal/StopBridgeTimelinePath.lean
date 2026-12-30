import StopBridgeTimelineHistory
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
abbrev Interval := ℕ × ℕ

def route : ℕ → List ℕ → List Interval
  | _,[] => []
  | k,i::l => (k,i) :: route (k+i) l

theorem durations (k : ℕ) (l : List ℕ) : (route k l).map Prod.snd = l := by
  induction l generalizing k with
  | nil => rfl
  | cons i l ih => rw [route,List.map_cons,ih]

theorem route_after (k : ℕ) (l r : List ℕ) :
    route k (l ++ r) = route k l ++ route (k+l.sum) r := by
  induction l generalizing k with
  | nil => simp [route]
  | cons i l ih => simp only [List.cons_append,route,ih,List.sum_cons,Nat.add_assoc]

def segments (b : ℕ → Menu E) (z : Interval) : Segment E :=
  ⟨max 1 z.2, by omega,fun j => b (z.1+j)⟩

theorem available (h : ∀ j, Available E (b j)) : CompactMenus (segments b) :=
  fun z j _ => h (z.1+j)

def schedule (k : ℕ) (h : Family m F) : Declared.Schedules Interval where
  paths := route k '' F
  finite := by
    obtain ⟨t,rfl⟩ := h.realized
    exact t.finite.image _
  inhabited := h.active.image _

def cost (b : ℕ → Menu E) (v : E) : ℕ → List ℕ → ℝ
  | _,[] => 0
  | k,i::l => (∑ j ∈ range i, (b (k+j)).width v)^2 + cost b v (k+i) l

theorem priced (b : ℕ → Menu E) (v : E) (k : ℕ) (hl : ∀ i ∈ l, 0 < i) :
    Declared.cost (Declared.price (segments b) v) (route k l) = cost b v k l := by
  induction l generalizing k with
  | nil => simp [cost,route,Declared.cost]
  | cons i l ih =>
    have hh := List.forall_mem_cons.mp hl
    rw [route,cost]
    change (segments b (k,i)).width v ^ 2 +
      Declared.cost (Declared.price (segments b) v) (route (k+i) l) = _
    rw [ih _ hh.2,Segment.width]
    simp only [segments,max_eq_right (show 1 ≤ i from hh.1)]

#print axioms durations
#print axioms route_after
#print axioms available
#print axioms priced
end QuantumLearning.StopBridge.Timeline
