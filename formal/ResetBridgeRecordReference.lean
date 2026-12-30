import ResetBridgeRecordPositive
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

structure PositiveLaw (Y α : Type) [MeasurableSpace Y] [Fintype α] [DecidableEq α] where
  op : VectorMeasure Y (Mat α)
  positive : ∀ s, MeasurableSet s → (op s).PosSemidef
  nonzero : 0 < (op Set.univ).trace.re

namespace PositiveLaw

variable (M : PositiveLaw Y α)

def size : ℝ := (M.op Set.univ).trace.re

def weight : Mat α →L[ℝ] ℝ := M.size⁻¹ • (pairMap (1:Mat α)).toContinuousLinearMap

lemma weight_eq (X : Mat α) : M.weight X = X.trace.re / M.size := by
  change M.size⁻¹ * rp 1 X = _
  rw [rp_comm,rp_one,div_eq_mul_inv,mul_comm]

lemma weight_nonneg (hs : MeasurableSet s) : 0 ≤ M.weight (M.op s) := by
  rw [M.weight_eq]
  exact div_nonneg (Complex.nonneg_iff.mp (M.positive _ hs).trace_nonneg).1 M.nonzero.le

def reference : Measure Y :=
  Measure.ofMeasurable (fun s _ => ENNReal.ofReal (M.weight (M.op s)))
    (by rw [M.op.empty,map_zero,ENNReal.ofReal_zero])
    (by
      intro f hm hd
      have h := (M.op.m_iUnion hm hd).mapL M.weight
      rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => M.weight_nonneg (hm i)) h.summable])

lemma reference_apply (hs : MeasurableSet s) :
    M.reference s = ENNReal.ofReal (M.weight (M.op s)) :=
  Measure.ofMeasurable_apply _ hs

lemma reference_real (hs : MeasurableSet s) :
    M.reference.real s = (M.op s).trace.re / M.size := by
  rw [measureReal_def, M.reference_apply hs, ENNReal.toReal_ofReal (M.weight_nonneg hs),
    M.weight_eq]

instance probability : IsProbabilityMeasure M.reference where
  measure_univ := by
    rw [M.reference_apply MeasurableSet.univ,M.weight_eq,size,div_self M.nonzero.ne',ENNReal.ofReal_one]

theorem absolute (s : Set Y) (hs : MeasurableSet s) (hz : M.reference s = 0) : M.op s = 0 := by
  have h := M.reference_real hs
  rw [measureReal_def,hz,ENNReal.toReal_zero] at h
  have he := (div_eq_zero_iff.mp h.symm).resolve_right M.nonzero.ne'
  exact (M.positive _ hs).trace_eq_zero_iff.mp
    (Complex.ext he (Complex.nonneg_iff.mp (M.positive _ hs).trace_nonneg).2.symm)

theorem density_exists :
    ∃ G : Y → Mat α, Integrable G M.reference ∧ StronglyMeasurable G ∧
      (∀ y, (G y).PosSemidef) ∧
      ∀ s, MeasurableSet s → (∫ y in s, G y ∂M.reference) = M.op s :=
  positive_matrix_density M.op M.absolute M.positive

end PositiveLaw

end QuantumLearning.Reset.Reuse.Records

#print axioms QuantumLearning.Reset.Reuse.Records.PositiveLaw.reference_real
#print axioms QuantumLearning.Reset.Reuse.Records.PositiveLaw.absolute
#print axioms QuantumLearning.Reset.Reuse.Records.PositiveLaw.density_exists
