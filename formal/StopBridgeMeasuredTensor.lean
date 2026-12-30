import StopBridgeMeasuredSpan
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
variable {V A B : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]

theorem Contains.bilinear {F : E → V} {G : E → A}
    (hf : Contains W F) (hg : Contains U G) (M : V →ₗ[ℝ] A →ₗ[ℝ] B) :
    Contains (W * U) (fun x => M (F x) (G x)) := by
  intro L
  let b := Module.finBasis ℝ V
  have he : (fun x => L (M (F x) (G x))) =
      ∑ i, (fun x => b.coord i (F x)) * (fun x => L (M (b i) (G x))) := by
    funext x
    rw [Finset.sum_apply]
    conv_lhs => rw [← b.sum_repr (F x)]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,Pi.mul_apply,
      smul_eq_mul,Module.Basis.coord_apply]
  rw [he]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.mul_mem_mul (hf (b.coord i)) (hg (L.comp (M (b i))))

omit [Fintype β] in
theorem Contains.tensor (hx : Contains W X) (hy : Contains U Y) :
    Contains (W * U) (fun x => X x ⊗ₖ Y x) :=
  hx.bilinear hy Matrix.kroneckerBilinear

theorem Contains.read (hx : Contains W X) (H : Mat α) :
    (fun x => rp H (X x)) ∈ W := hx (pairMap H)

#print axioms Contains.bilinear
#print axioms Contains.tensor
#print axioms Contains.read
end MeasurablePolicy
end QuantumLearning.StopBridge
