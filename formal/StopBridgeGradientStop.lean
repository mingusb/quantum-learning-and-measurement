import StopBridgeGradientBenchmark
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
open MeasurablePolicy.Extended

theorem extended (T : Layout E) : Regular (experiments T) := by
  intro Ω _ P hp
  exact physical (physical_iff.mp hp)

theorem simple (T : Layout E) : Regular T.simple := by
  intro Ω _ P hp
  exact physical (QubitTree.physical hp)

variable [FiniteDimensional ℝ E]
theorem stop (T : Layout E) (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ v : E, g v = 1 ∧ (∀ w, g w = 1 → T.value v ≤ T.value w) ∧
      ((T.value v = 0 ∧ variances (experiments T) g = ∅) ∨
       (0 < T.value v ∧ IsLeast (variances (experiments T) g) (1 / T.value v) ∧
         1 / T.value v ∈ variances (Draw T.simple) g)) := by
  rw [experiments_eq]
  exact exact_variance T.benchmark (simple T) g hg

theorem stop_attain (T : Layout E) {g : E →L[ℝ] ℝ} {v : E} (hv : g v = 1)
    (hp : 0 < T.value v) (hm : ∀ w, g w = 1 → T.value v ≤ T.value w) :
    ∃ (ι : Type) (_ : Fintype ι) (Ω : ι → Type) (_ : ∀ i, Fintype (Ω i))
      (w : ι → ℝ) (P : ∀ i, Ω i → E → ℝ) (Z : (Σ i, Ω i) → ℝ),
      Fintype.card ι ≤ Module.finrank ℝ E + 1 ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, QubitTree T (P i)) ∧ PhysicalLaw T (mixed w P) ∧
      HasFDerivAt (expected (mixed w P) Z) g 0 ∧ risk (mixed w P) Z = 1 / T.value v := by
  obtain ⟨ι,f,Ω,d,w,P,Z,hc,hw,ht,hd,hh,hy,he⟩ := attain T hv hp hm
  exact ⟨ι,f,Ω,d,w,P,Z,hc,hw,ht,hd,hh,full (extended T hh) hy,he⟩

#print axioms extended
#print axioms stop
#print axioms stop_attain
end Gradient
end QuantumLearning.StopBridge
