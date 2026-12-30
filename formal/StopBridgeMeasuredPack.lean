import StopBridgeMeasuredFlag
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
def pack (C : ∀ i, Operation β (A i)) : Operation β (Sigma A) where
  aux := Σ i, (C i).aux
  finite := inferInstance
  op j := (view A j.1)ᴴ * (C j.1).op j.2

omit [Fintype β] in
theorem effect (C : ∀ i, Operation β (A i)) :
    (pack C).pull 1 = ∑ i, (C i).pull 1 := by
  unfold Operation.pull
  refine (Fintype.sum_sigma (fun j : Σ i, (C i).aux =>
    ((pack C).op j)ᴴ * 1 * (pack C).op j)).trans ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [pack]
  rw [Matrix.mul_one,Matrix.mul_one,conjTranspose_mul,conjTranspose_conjTranspose]
  change ((C i).op j)ᴴ * view A i * ((view A i)ᴴ * (C i).op j) = _
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (view A i),on,Matrix.one_mul]

theorem packed (C : ∀ i, Operation β (A i)) (Z : Mat β) :
    (pack C).push Z = ∑ i, (view A i)ᴴ * (C i).push Z * view A i := by
  unfold Operation.push
  refine (Fintype.sum_sigma (fun j : Σ i, (C i).aux =>
    (pack C).op j * Z * ((pack C).op j)ᴴ)).trans ?_
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [pack,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem component (C : ∀ i, Operation β (A i)) (Z : Mat β) (i : ι) :
    view A i * (pack C).push Z * (view A i)ᴴ = (C i).push Z := by
  rw [packed,Matrix.mul_sum,Matrix.sum_mul,Fintype.sum_eq_single i]
  · simp only [← Matrix.mul_assoc,on,Matrix.one_mul]
    rw [Matrix.mul_assoc,on,Matrix.mul_one]
  · intro j h
    simp only [← Matrix.mul_assoc,off h.symm,Matrix.zero_mul]

#print axioms effect
#print axioms component
end Packet
end MeasurablePolicy
end QuantumLearning.StopBridge
