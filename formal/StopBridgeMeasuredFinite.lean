import StopBridgeMeasuredArchive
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
open WordFamily StopHull StopTail
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq α] {T : Layout E}
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem count_branch [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {C : ∀ i, Operation α (A i)} (hc : Complete C) :
    Normalized Measure.count C :=
  ⟨Integrable.of_finite,(integral_count _).trans hc⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Ω] in
theorem marginal_count [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (G : ι → Ω → E → ℝ) : marginal G = Aggregate Measure.count G :=
  funext fun _ => funext fun _ => (integral_count _).symm

theorem finite (h : Archive Ω T X P) : Policy Ω T X P := by
  induction h with
  | measure _ hh => exact .measure _ hh
  | @process α I _ _ _ A _ _ C t X G hc _ ih =>
    let _ : MeasurableSpace I := ⊤
    let _ : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
    rw [marginal_count]
    exact .process (count_branch hc) (good:=fun _ => True) (Filter.Eventually.of_forall fun _ => trivial)
      (fun _ _ => Integrable.of_finite.aestronglyMeasurable) (fun i _ => ih i)
  | step hc _ ih => exact .step hc ih

theorem equivalent (hx : ∀ x, (X x).PosSemidef) :
    Policy Ω T X P ↔ Archive Ω T X P := ⟨fun h => h.reduce hx,finite⟩

def Measured (T : Layout E) (P : Ω → E → ℝ) :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (X : Mat α),
    X.PosSemidef ∧ X.trace = 1 ∧ Policy Ω T (fun _ => X) P

theorem measured_iff : Measured T P ↔ Physical T P := by
  constructor
  · rintro ⟨α,_,_,X,hx,ht,h⟩
    exact ⟨α,_,_,X,hx,ht,h.reduce fun _ => hx⟩
  · rintro ⟨α,_,_,X,hx,ht,h⟩
    exact ⟨α,_,_,X,hx,ht,finite h⟩

#print axioms equivalent
#print axioms measured_iff
end MeasurablePolicy
end QuantumLearning.StopBridge
