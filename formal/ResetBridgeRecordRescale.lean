import ResetBridgePortReturn
import BlockCubature
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Reuse.Records
open QuantumLearning.StopBridge
open MeasureTheory

variable {α β ι Ω E I J : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ι] [Fintype Ω] [Fintype J]
variable {B : Declared.Blocks I E} {S : Set (List I)} {D : Set E}
variable {U : Ω → E → Mat α →ₗ[ℝ] ℝ} {P : Ω → E → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
variable {A : Y → Type} [∀ y, Fintype (A y)] [∀ y, DecidableEq (A y)]
variable {C : ∀ y, Operation α (A y)}

def rescale (r : ℝ) (C : Operation α β) : Operation α β :=
  ⟨C.aux,C.finite,fun j => √r • C.op j⟩

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
lemma rescale_push {r : ℝ} (hr : 0 ≤ r) (C : Operation α β) (X : Mat α) :
    (rescale r C).push X = r • C.push X := by
  simp only [Operation.push,rescale,Matrix.smul_mul,Matrix.mul_smul,
    conjTranspose_smul, star_trivial,smul_smul,Real.mul_self_sqrt hr,Finset.smul_sum]
  rfl

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
lemma rescale_pull {r : ℝ} (hr : 0 ≤ r) (C : Operation α β) (H : Mat β) :
    (rescale r C).pull H = r • C.pull H := by
  simp only [Operation.pull,rescale,Matrix.smul_mul,Matrix.mul_smul,
    conjTranspose_smul,star_trivial,smul_smul,Real.mul_self_sqrt hr,Finset.smul_sum]
  rfl

structure Density (μ : Measure Y) {A : Y → Type} [∀ y, Fintype (A y)]
    [∀ y, DecidableEq (A y)] (C : ∀ y, Operation α (A y)) : Prop where
  integrable : Integrable (fun y => (C y).pull 1) μ
  complete : (∫ y, (C y).pull 1 ∂μ) = 1

theorem Density.selected (h : Density μ C) {q : Y → ι → ℝ}
    (hq : ∀ i, Integrable (fun y => q y i) μ) :
    ∃ (k : ℕ) (b : Fin k → Y) (w : Fin k → ℝ), (∀ i, 0 ≤ w i) ∧
      Complete (fun i => rescale (w i) (C (b i))) ∧
      ∀ i, ∑ j, w j * q (b j) i = ∫ y, q y i ∂μ := by
  obtain ⟨k,b,w,hw,hc,he⟩ := Block.Cubature.simultaneous h.integrable hq
  refine ⟨k,b,w,hw,?_,he⟩
  simp only [Complete,rescale_pull (hw _),hc,h.complete]

end QuantumLearning.Reset.Reuse.Records

#print axioms QuantumLearning.Reset.Reuse.Records.rescale_push
#print axioms QuantumLearning.Reset.Reuse.Records.rescale_pull
#print axioms QuantumLearning.Reset.Reuse.Records.Density.selected
