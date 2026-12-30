import StopBridgeMeasuredPack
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
def decode (α : Type) [DecidableEq α] (A : ι → Type) [∀ i, DecidableEq (A i)] (i : ι) :
    Operation (α × Sigma A) (α × A i) :=
  ⟨Unit,inferInstance,fun _ => (1 : Mat α) ⊗ₖ view A i⟩

theorem instrument : Complete (decode α A) := by
  unfold Complete Operation.pull
  simp only [decode,Matrix.mul_one,conjTranspose_kronecker,
    conjTranspose_one,← mul_kronecker_mul]
  let L : Mat (Sigma A) →ₗ[ℝ] Mat (α × Sigma A) := Matrix.kroneckerBilinear 1
  change ∑ i, ∑ _ : Unit, L ((view A i)ᴴ * view A i) = 1
  simp only [Fintype.sum_unique]
  rw [← map_sum,complete]
  exact Matrix.one_kronecker_one

theorem read (C : ∀ i, Operation β (A i)) (H : Mat α) (Z : Mat β) (i : ι) :
    (decode α A i).push (H ⊗ₖ (pack C).push Z) = H ⊗ₖ (C i).push Z := by
  unfold Operation.push
  change (∑ _ : Unit, ((1 : Mat α) ⊗ₖ view A i) * (H ⊗ₖ (pack C).push Z) *
    ((1 : Mat α) ⊗ₖ view A i)ᴴ) = H ⊗ₖ (C i).push Z
  rw [Fintype.sum_unique,conjTranspose_kronecker,conjTranspose_one,
    ← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,component]

omit [Fintype Ω] in
theorem release {R : Family Ω E} (h : Closed R)
    {Q : ι → Ω → E → ℝ}
    (hq : ∀ i, R (fun x => X x ⊗ₖ (C i).push (Y x)) (Q i)) :
    R (fun x => X x ⊗ₖ (pack C).push (Y x)) (marginal Q) := by
  refine h instrument fun i => ?_
  simp only [Function.comp_def,read]
  exact hq i

#print axioms instrument
#print axioms read
#print axioms release
end Packet
end MeasurablePolicy
end QuantumLearning.StopBridge
