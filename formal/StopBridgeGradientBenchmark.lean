import StopBridgeGradientMean
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace Gradient
open StopHull StopTail
variable {E α β Ω ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype Ω]
  {X : E → Mat α} {Y : E → Mat β} {P : Ω → E → ℝ} {Z : Ω → ℝ}
  {g : E →L[ℝ] ℝ} {T : Layout E}
variable {A D : Procedures E} {F : E → ℝ} {K : Set (E →L[ℝ] ℝ)}

def Regular (A : Procedures E) : Prop :=
  ∀ {Ω : Type} [Fintype Ω] {P : Ω → E → ℝ}, A Ω P → ∀ y, DifferentiableAt ℝ (P y) 0

theorem Regular.draw (h : Regular D) : Regular (Draw D) := by
  intro Ω _ P hp
  cases hp with
  | mix _ _ _ hd =>
    rintro ⟨i,z⟩
    exact (h (hd i) z).const_mul _

theorem Regular.eq (h : Regular A) (g : E →L[ℝ] ℝ) :
    variances A g = risks A g := by
  refine Set.Subset.antisymm (subset A g) ?_
  rintro r ⟨Ω,f,P,Z,hp,hy,he⟩
  exact ⟨Ω,f,P,Z,hp,full (h hp) hy,he⟩

theorem exact_variance [FiniteDimensional ℝ E] (h : Benchmark D A K F) (hd : Regular D)
    (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ v : E, g v = 1 ∧ (∀ w, g w = 1 → F v ≤ F w) ∧
      ((F v = 0 ∧ variances A g = ∅) ∨
       (0 < F v ∧ IsLeast (variances A g) (1 / F v) ∧ 1 / F v ∈ variances (Draw D) g)) := by
  obtain ⟨v,hv,hm,ht⟩ := h.exact g hg
  refine ⟨v,hv,hm,?_⟩
  rcases ht with ⟨hz,he⟩ | ⟨hp,hl,ha⟩
  · exact Or.inl ⟨hz,Set.eq_empty_of_subset_empty (he ▸ subset A g)⟩
  rw [← Regular.eq (Regular.draw hd)] at ha
  refine Or.inr ⟨hp,⟨?_,fun _ hr => hl.2 (subset A g hr)⟩,ha⟩
  obtain ⟨Ω,f,P,Z,hh,hy,he⟩ := ha
  exact ⟨Ω,f,P,Z,h.allows hh,hy,he⟩

#print axioms Regular.draw
#print axioms Regular.eq
#print axioms exact_variance
end Gradient
end QuantumLearning.StopBridge
