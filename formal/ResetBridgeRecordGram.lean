import ResetBridgeRecordDensity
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

def rows (C : Operation α β) : Matrix C.aux (β × α) ℂ :=
  Matrix.of (fun r x => C.op r x.1 x.2)

def dualChoi (C : Operation α β) : Mat (β × α) := (rows C)ᴴ * rows C

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
lemma dualChoi_pos (C : Operation α β) : (dualChoi C).PosSemidef :=
  posSemidef_conjTranspose_mul_self _

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
lemma dualChoi_apply (C : Operation α β) (i j : β) (x y : α) :
    dualChoi C (i,x) (j,y) = ∑ r, conj (C.op r i x) * C.op r j y := by
  rw [dualChoi, Matrix.mul_apply]
  rfl

def factor (K : Mat (β × α)) : Operation α β where
  aux := β × α
  finite := inferInstance
  op r := Matrix.of (fun i x => CFC.sqrt K r (i,x))

lemma rows_factor (K : Mat (β × α)) : rows (factor K) = CFC.sqrt K := rfl

theorem factor_reconstruct (hk : K.PosSemidef) : dualChoi (factor K) = K := by
  change (CFC.sqrt K)ᴴ * CFC.sqrt K = K
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self _ hk.nonneg

omit [Fintype α] [DecidableEq α] in
lemma dualChoi_fold (C : Operation α β) : traceOut (dualChoi C) = C.pull 1 := by
  ext x y
  simp only [traceOut,dualChoi_apply, Operation.pull, Matrix.mul_one, Matrix.sum_apply,
    Matrix.mul_apply,conjTranspose_apply,Complex.star_def]
  exact Finset.sum_comm

end QuantumLearning.Reset.Reuse.Records

#print axioms QuantumLearning.Reset.Reuse.Records.dualChoi_pos
#print axioms QuantumLearning.Reset.Reuse.Records.factor_reconstruct
#print axioms QuantumLearning.Reset.Reuse.Records.dualChoi_fold
