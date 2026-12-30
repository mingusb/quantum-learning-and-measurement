import StopBridgeMeasuredDensity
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
open Phase.Certification.Integrated.Cuts.Sequential
variable [DecidableEq α] [DecidableEq β]
namespace Report
private def atom : Events where
  X := Unit
  measurable := ⊤
  mass := Measure.count
  finite := inferInstance
  good _ := True
  full := Filter.Eventually.of_forall fun _ => trivial

private instance : MeasurableSingletonClass atom.X := ⟨fun _ => trivial⟩

def single (C : Operation β α) : Report β where
  events := atom
  system _ := ⟨α,inferInstance,inferInstance⟩
  map _ := C
  integrable := by
    let _ : Fintype atom.X := inferInstanceAs (Fintype Unit)
    exact Integrable.of_finite

theorem single_effect (C : Operation β α) : (single C).effect = C.pull 1 := by
  let _ : Fintype atom.X := inferInstanceAs (Fintype Unit)
  let _ : Unique atom.X := inferInstanceAs (Unique Unit)
  change (∫ _ : atom.X, C.pull 1 ∂Measure.count) = _
  rw [integral_count,Fintype.sum_unique]

omit [Fintype Ω] in
theorem single_expected (C : Operation β α) (P : Ω → E → ℝ) :
    (single C).expected (fun _ => P) = P := by
  let _ : Fintype atom.X := inferInstanceAs (Fintype Unit)
  let _ : Unique atom.X := inferInstanceAs (Unique Unit)
  funext y x
  change (∫ _ : atom.X, P y x ∂Measure.count) = _
  rw [integral_count,Fintype.sum_unique]

omit [Fintype Ω] in
theorem single_measurable (C : Operation β α) (P : Ω → E → ℝ) :
    (single C).Measurable (fun _ => P) :=
  fun _ _ => aestronglyMeasurable_const

#print axioms single_effect
#print axioms single_expected
#print axioms single_measurable
end Report
end MeasurablePolicy
end QuantumLearning.StopBridge
