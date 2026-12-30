import StopBridgeTimelineEligibility
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge.Timeline
open StopHull StopTail Prices
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m n k i j : ℕ} {F : Set (List ℕ)} {t u : Tree} {d : Choices} {c : ℕ → Tree}
  {a : ℕ → Gate E} {v : E} {p q : ℕ → ℝ} {D : Finset ℕ}
def next (a : ℕ → Gate E) (k m : ℕ) (F : Set (List ℕ)) (v : E) (i : ℕ) :=
  value a (k+i) (m-i) (suffixes F i) v

theorem continuation (h : Family m (Prices.Tree.node d c).allowed) (hi : i ∈ d.set) :
    next a k m (Prices.Tree.node d c).allowed v i = (install a (c i) (k+i)).value v := by
  have hw : Tree.Whole m (.node d c) := h.total
  rw [next,suffix hi,installed (Tree.family (hw.child hi).2) rfl]

theorem bellman (a : ℕ → Gate E) (k : ℕ) (v : E) (h : Family m F) (hm : 0 < m) :
    IsGreatest (opportunities a k m v (possible m F) (next a k m F v))
      (value a k m F v) := by
  obtain ⟨t,rfl⟩ := h.realized
  cases t with
  | endRun =>
    exact False.elim (h.no_nil hm (by simp [Prices.Tree.allowed]))
  | node d c =>
    have hw : Tree.Whole m (.node d c) := h.total
    rw [permitted h,installed h rfl,eq_of_agree (fun i hi => continuation h hi)]
    exact install_value a k v hw.limit c

theorem information [FiniteDimensional ℝ E] (a : ℕ → Gate E) (k : ℕ) (v : E)
    (h : Family m F) :
    IsGreatest {r : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ),
        MeasurablePolicy.Extended.PhysicalLaw (policy a k h) P ∧
        StopFilter.information (observe v P) = r}
      (value a k m F v) := by
  rw [value,dite_eq_left h]
  exact MeasurablePolicy.Extended.optimal _ _

#print axioms continuation
#print axioms bellman
#print axioms information
end QuantumLearning.StopBridge.Timeline
