import StopBridgeGradientProfile
import StopBridgeSide
import StopBridgeMeasuredPrograms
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
variable [FiniteDimensional ℝ E] {A D : Procedures E} {F : E → ℝ}
  {K : Set (E →L[ℝ] ℝ)}
def precisions (A : Procedures E) (g : E →L[ℝ] ℝ) :=
  {z | ∃ r ∈ variances A g, 0 < r ∧ 1 / r = z}

omit [FiniteDimensional ℝ E] in
theorem inverse {v : E} (hv : g v = 1) (hm : ∀ w, g w = 1 → F v ≤ F w)
    (hp : 0 < F v) (hl : IsLeast (variances A g) (1 / F v)) :
    IsGreatest (precisions A g) (unitPrecision g F) := by
  rw [precision_at hv hm]
  constructor
  · exact ⟨_,hl.1,by positivity,one_div_one_div _⟩
  rintro _ ⟨r,hr,hp',rfl⟩
  rw [← one_div_one_div (F v)]
  exact one_div_le_one_div_of_le (by positivity) (hl.2 hr)

theorem sharp (h : Benchmark D A K F) (hd : Regular D) (hg : g ≠ 0) :
    (unitPrecision g F = 0 ∧ variances A g = ∅) ∨
    (0 < unitPrecision g F ∧ IsGreatest (precisions A g) (unitPrecision g F) ∧
      unitPrecision g F ∈ precisions (Draw D) g) := by
  obtain ⟨v,hv,hm,ht⟩ := exact_variance h hd g hg
  rcases ht with ⟨hz,he⟩ | ⟨hp,hl,ha⟩
  · exact Or.inl ⟨(precision_at hv hm).trans hz,he⟩
  refine Or.inr ⟨hp.trans_eq (precision_at hv hm).symm,inverse hv hm hp hl,
    _,ha,by positivity,?_⟩
  rw [one_div_one_div,precision_at hv hm]

theorem stop_precision (T : Layout E) (hg : g ≠ 0) :
    (unitPrecision g T.value = 0 ∧ variances (MeasurablePolicy.Extended.experiments T) g = ∅) ∨
    (0 < unitPrecision g T.value ∧
      IsGreatest (precisions (MeasurablePolicy.Extended.experiments T) g) (unitPrecision g T.value) ∧
      unitPrecision g T.value ∈ precisions (Draw T.simple) g) := by
  rw [MeasurablePolicy.Extended.experiments_eq]
  exact sharp T.benchmark (simple T) hg

#print axioms inverse
#print axioms sharp
#print axioms stop_precision
end Gradient
end QuantumLearning.StopBridge
