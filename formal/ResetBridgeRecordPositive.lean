import ResetBridgeRecordReuse
import LearnBridgeStrongRadon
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
open scoped ENNReal
open QuantumLearning.Control
variable {s : Set Y} {ν : Measure Y}

theorem positive_matrix_density [SigmaFinite ν] (M : VectorMeasure Y (Mat α))
    (ha : ∀ s, MeasurableSet s → ν s = 0 → M s = 0)
    (hp : ∀ s, MeasurableSet s → (M s).PosSemidef) :
    ∃ G : Y → Mat α, Integrable G ν ∧ StronglyMeasurable G ∧ (∀ y, (G y).PosSemidef) ∧
      ∀ s, MeasurableSet s → (∫ y in s, G y ∂ν) = M s := by
  let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := α)
  let L := e.toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv
  let K := L.symm.toContinuousLinearMap
  let Q : VectorMeasure Y (Probe.Op (EuclideanSpace ℂ α)) :=
    M.mapRange e.toAlgEquiv.toLinearEquiv.toLinearMap.toAddMonoidHom L.continuous
  have he (s) : Q s = e (M s) := rfl
  have h0 (s) (hs : MeasurableSet s) (h : ν s = 0) : Q s = 0 := by
    rw [he,ha s hs h,map_zero]
  have h1 (s) (hs : MeasurableSet s) : 0 ≤ Q s := by
    rw [he]
    exact map_nonneg e (hp _ hs).nonneg
  obtain ⟨G,hi,hm,hg,ht⟩ := Feedback.measurable_positive Q h0 h1
  refine ⟨_,K.integrable_comp hi,K.continuous.comp_stronglyMeasurable hm,?_,fun s hs => ?_⟩
  · exact fun y => Matrix.nonneg_iff_posSemidef.mp (map_nonneg e.symm (hg y))
  · rw [K.integral_comp_comm hi.integrableOn,ht s hs,he]
    exact e.symm_apply_apply _

end QuantumLearning.Reset.Reuse.Records

#print axioms QuantumLearning.Reset.Reuse.Records.positive_matrix_density
