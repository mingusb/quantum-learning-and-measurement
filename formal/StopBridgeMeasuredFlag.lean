import StopBridgeMeasuredDevice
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
namespace Packet
variable [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)] [DecidableEq α] {C : ∀ i, Operation β (A i)}
def view (A : ι → Type) [∀ i, DecidableEq (A i)] (i : ι) : Matrix (A i) (Sigma A) ℂ :=
  (1 : Mat (Sigma A)).submatrix (Sigma.mk i) id

theorem block (i j : ι) :
    view A i * (view A j)ᴴ = (1 : Mat (Sigma A)).submatrix (Sigma.mk i) (Sigma.mk j) := by
  rw [view,view,conjTranspose_submatrix,conjTranspose_one,← submatrix_mul _ _ _ _ _
    Function.bijective_id,Matrix.one_mul]

theorem on (i : ι) : view A i * (view A i)ᴴ = 1 := by
  rw [block]
  exact submatrix_one _ fun x y h => eq_of_heq (Sigma.mk.inj h).2

theorem off {i j : ι} (hne : i ≠ j) : view A i * (view A j)ᴴ = 0 := by
  rw [block]
  ext x y
  exact Matrix.one_apply_ne (fun h => hne (Sigma.mk.inj h).1)

theorem complete : ∑ i, (view A i)ᴴ * view A i = 1 := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [view,conjTranspose_submatrix,conjTranspose_one,Matrix.mul_apply,submatrix_apply]
  refine (Fintype.sum_sigma (fun z => (1 : Mat (Sigma A)) x z * (1 : Mat (Sigma A)) z y)).symm.trans ?_
  exact congrArg (fun M : Mat (Sigma A) => M x y) (Matrix.one_mul 1)

#print axioms on
#print axioms off
#print axioms complete
end Packet
end MeasurablePolicy
end QuantumLearning.StopBridge
