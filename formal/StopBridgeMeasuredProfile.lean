import StopBridgeMeasuredSettings
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Schedules
open QuantumLearning.Reset.Precision
variable {I : Type} {Q : I → Submodule ℝ (E → ℝ)} {S : Set (List I)} {i : I}
  {B : Declared.Blocks I E} [DecidableEq α]
namespace Settings
open WordFamily Exclusive Declared
variable {n m : ℕ}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {σ : I → Segment E} {s : Segment E}
variable (T : Declared.Schedules I)
def settings (σ : I → Segment E) (T : Declared.Schedules I) : Procedures E :=
  fun _ _ P => Realizable (Flexible σ) T.paths P

theorem settings_eq (h : Basis σ) : settings σ T = T.all (Flexible σ) :=
  realizable_eq (flexible_model h) T.finite

theorem maximum (h : Basis σ) (v : E) :
    IsGreatest {z : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ),
      Realizable (Flexible σ) T.paths P ∧ StopFilter.information (observe v P) = z}
      (T.value σ v) := by
  simpa only [realizable_iff (flexible_model h) T.finite] using T.menu_maximum σ v

theorem benchmark (h : Basis σ) :
    Benchmark (T.simple σ) (settings σ T) (T.attainable σ) (T.value σ) := by
  rw [settings_eq T h]
  exact T.flexible σ

theorem precision (h : Basis σ) (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ v : E, g v = 1 ∧ (∀ w, g w = 1 → T.value σ v ≤ T.value σ w) ∧
      ((T.value σ v = 0 ∧ risks (settings σ T) g = ∅) ∨
       (0 < T.value σ v ∧ IsLeast (risks (settings σ T) g) (1 / T.value σ v) ∧
         1 / T.value σ v ∈ risks (Draw (T.simple σ)) g)) :=
  (benchmark T h).exact g hg

theorem profile (h : ∀ i, FiniteMenu (σ i)) (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ v : E, g v = 1 ∧ (∀ w, g w = 1 → T.value σ v ≤ T.value σ w) ∧
      ((T.value σ v = 0 ∧ risks (settings σ T) g = ∅) ∨
       (0 < T.value σ v ∧ IsLeast (risks (settings σ T) g) (1 / T.value σ v) ∧
         1 / T.value σ v ∈ risks (Draw (T.simple σ)) g)) :=
  precision T (finite_basis h) g hg

#print axioms maximum
#print axioms benchmark
#print axioms precision
#print axioms profile
end Settings
end Schedules
end MeasurablePolicy
end QuantumLearning.StopBridge
