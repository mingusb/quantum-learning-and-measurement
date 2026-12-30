import StopBridgeTimelinePath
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
open scoped Classical

def preset (b : ℕ → Menu E) (k m : ℕ) (F : Set (List ℕ)) (v : E) :=
  if h : Family m F then (schedule k h).value (segments b) v else 0

theorem preset_eq (h : Family m F) :
    preset b k m F = (schedule k h).value (segments b) := by
  funext v
  rw [preset,dite_eq_left h]

theorem best (b : ℕ → Menu E) (k : ℕ) (v : E) (h : Family m F) :
    IsGreatest (cost b v k '' F) (preset b k m F v) := by
  rw [preset_eq h]
  constructor
  · obtain ⟨l,hl,he⟩ := (schedule k h).best_mem (segments b) v
    exact ⟨l,hl,by rw [Declared.Schedules.value,← he,priced b v k (h.positive _ hl)]⟩
  rintro _ ⟨l,hl,rfl⟩
  rw [← priced b v k (h.positive _ hl)]
  exact (schedule k h).dominates (segments b) v _ ⟨l,hl,rfl⟩

theorem preset_information (hb : ∀ j, Available E (b j)) (k : ℕ) (v : E) (h : Family m F) :
    IsGreatest {r : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ),
      Realizable (segments b) (route k '' F) P ∧ StopFilter.information (observe v P) = r}
      (preset b k m F v) := by
  rw [preset_eq h]
  exact MeasurablePolicy.Secant.Menu.Ordered.Feed.maximum (schedule k h) (available hb) v

theorem profile (hb : ∀ j, Available E (b j)) (h : Family m F) (hg : g ≠ 0) :
    ∃ v : E, g v = 1 ∧ (∀ w, g w = 1 → preset b 0 m F v ≤ preset b 0 m F w) ∧
      ((preset b 0 m F v = 0 ∧
        Gradient.variances (laboratory (segments b) (schedule 0 h)) g = ∅) ∨
       (0 < preset b 0 m F v ∧ IsLeast (Gradient.variances
         (laboratory (segments b) (schedule 0 h)) g) (1 / preset b 0 m F v) ∧
         1 / preset b 0 m F v ∈
           Gradient.variances (Draw ((schedule 0 h).simple (segments b))) g)) := by
  rw [preset_eq h]
  exact Gradient.profile _ (available hb) _ hg

#print axioms best
#print axioms preset_information
#print axioms profile
end QuantumLearning.StopBridge.Timeline
