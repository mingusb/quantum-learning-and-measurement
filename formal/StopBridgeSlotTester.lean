import StopBridgeSlotState
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius.Slot
open Phase.UnitaryMemory Phase.Operations

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

variable {U : Mat D} {F : Operation (Slots m D) B} {H : B → Mat (Slots m D)}

def record (H : B → Mat A) : Operation A B where
  toFun X := Matrix.diagonal fun b => (H b * X).trace
  map_add' X Y := by
    simp only [Matrix.mul_add,Matrix.trace_add,Matrix.diagonal_add]
  map_smul' c X := by
    simp only [Matrix.mul_smul,Matrix.trace_smul,← Matrix.diagonal_smul]
    rfl

omit [DecidableEq A] [Fintype B] in
theorem record_apply (H : B → Mat A) (X : Mat A) :
    record H X = Matrix.diagonal (fun b => (H b * X).trace) := rfl

omit [Fintype B] in
theorem record_choi (H : B → Mat A) :
    choi (record H) = blockDiagonal (fun b => (H b)ᵀ) := by
  ext i j
  rw [choi,Matrix.of_apply,record_apply,Matrix.diagonal_apply,Matrix.blockDiagonal_apply,
    Matrix.trace_mul_comm,Matrix.trace_single_mul,one_smul,Matrix.transpose_apply]

theorem block_positive {X : B → Mat A} (hx : ∀ b, (X b).PosSemidef) :
    (blockDiagonal X).PosSemidef := by
  choose M hM using fun b =>
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hx b).nonneg
  have he : X = fun b => (M b)ᴴ * M b := by
    funext b
    rw [← Matrix.star_eq_conjTranspose]
    exact hM b
  rw [he,Matrix.blockDiagonal_mul,← Matrix.blockDiagonal_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem tester_experiment (h : JointTester H) : StateExperiment (record H) := by
  constructor
  · rw [complete_iff,record_choi]
    exact block_positive (fun b => (h.positive b).transpose)
  intro C hc
  rw [record_apply,Matrix.trace_diagonal,← Matrix.trace_sum,← Matrix.sum_mul]
  exact h.normalized C hc

#print axioms record_choi
#print axioms tester_experiment
end Phase.Radius.Slot
