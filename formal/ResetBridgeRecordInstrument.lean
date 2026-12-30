import ResetBridgeRecordChannel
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
open QuantumLearning.CombFactor
variable {K : Mat (β × α)} {O : Operation α β}

lemma factor_back (hk : K.PosSemidef) (H : Mat β) :
    (factor K).pull H = back H K := by rw [← back_identity,factor_reconstruct hk]

lemma factor_forward (hk : K.PosSemidef) (X : Mat α) :
    (factor K).push X = forward X K := by rw [← forward_identity,factor_reconstruct hk]

lemma factor_effect (hk : K.PosSemidef) : (factor K).pull 1 = traceOut K := by
  rw [← dualChoi_fold,factor_reconstruct hk]

structure Choi (Y α β : Type) [MeasurableSpace Y] [DecidableEq α] [Fintype β] where
  op : VectorMeasure Y (Mat (β × α))
  positive : ∀ s, MeasurableSet s → (op s).PosSemidef
  normal : traceOut (op Set.univ) = 1

namespace Choi

variable (M : Choi Y α β)

lemma trace_total : (M.op Set.univ).trace = Fintype.card α := by
  rw [← foldTrace,M.normal,trace_one]

variable [Nonempty α]

def law : PositiveLaw Y (β × α) where
  op := M.op
  positive := M.positive
  nonzero := by rw [M.trace_total,Complex.natCast_re]; positivity

def record (y : Y) := factor (M.law.density y)

lemma trace_density : ∀ᵐ y ∂M.law.reference,
    ((M.record y).pull 1).trace.re = (Fintype.card α : ℝ) := by
  filter_upwards [M.law.trace_ae] with y hy
  rw [record,factor_effect (M.law.psd y),foldTrace,hy]
  change (M.op Set.univ).trace.re = _
  rw [M.trace_total,Complex.natCast_re]

lemma backward (H : Mat β) (y : Y) :
    (M.record y).pull H = back H (M.law.density y) :=
  factor_back (M.law.psd _) _

lemma output (X : Mat α) (y : Y) :
    (M.record y).push X = forward X (M.law.density y) :=
  factor_forward (M.law.psd _) _

lemma output_integrable (X : Mat α) :
    Integrable (fun y => (M.record y).push X) M.law.reference := by
  simp only [M.output]
  exact (forward (β := β) X).toContinuousLinearMap.integrable_comp M.law.integrable

lemma pull_integrable (H : Mat β) :
    Integrable (fun y => (M.record y).pull H) M.law.reference := by
  simp only [M.backward]
  exact (back (α := α) H).toContinuousLinearMap.integrable_comp M.law.integrable

end Choi

end QuantumLearning.Reset.Reuse.Records

#print axioms QuantumLearning.Reset.Reuse.Records.factor_back
#print axioms QuantumLearning.Reset.Reuse.Records.factor_forward
#print axioms QuantumLearning.Reset.Reuse.Records.Choi.trace_density
#print axioms QuantumLearning.Reset.Reuse.Records.Choi.output_integrable
#print axioms QuantumLearning.Reset.Reuse.Records.Choi.pull_integrable
