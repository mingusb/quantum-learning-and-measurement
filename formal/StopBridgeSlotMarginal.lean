import StopBridgeSlotValid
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

variable {P : ι → Matrix (B × A) (D × D) ℂ}
  {F : Operation (D × D) (B × A)}

def packed (P : ι → Matrix (B × A) (D × D) ℂ) : Matrix (B × ι) (D × D × A) ℂ :=
  Matrix.of fun z u => P z.2 (z.1,u.2.2) (u.1,u.2.1)

omit [DecidableEq ι] [DecidableEq A] [DecidableEq B] [Fintype A] in
theorem marginal_unit (P : ι → Matrix (B × A) (D × D) ℂ) (i j : D × D) :
    marginal B A (applyK P (Matrix.single i j 1)) =
      ((packed P)ᴴ * packed P).submatrix (channelFiber j) (channelFiber i) := by
  ext a c
  rw [marginal_apply,Matrix.submatrix_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  change choi (applyK P) (i,b,c) (j,b,a) = _
  rw [applyK_choi,Matrix.mul_apply]
  exact sum_congr rfl fun r _ => mul_comm _ _

omit [DecidableEq ι] [DecidableEq A] [DecidableEq B] in
theorem marginal_pin (P : ι → Matrix (B × A) (D × D) ℂ) (x : Ket A) (C : Mat (D × D)) :
    ((channelPin (packed P) x)ᴴ * channelPin (packed P) x * C).trace =
      star x.ofLp ⬝ᵥ (marginal B A (applyK P C) *ᵥ x.ofLp) := by
  refine Matrix.induction_on' C ?_ ?_ ?_
  · simp
  · intro U V hU hV
    rw [Matrix.mul_add,Matrix.trace_add,map_add,map_add,Matrix.add_mulVec,dotProduct_add,hU,hV]
  intro i j z
  have he : Matrix.single i j z = z • (Matrix.single i j 1 : Mat (D × D)) := by
    ext a b
    simp [Matrix.single_apply,mul_ite]
  rw [he,Matrix.mul_smul,Matrix.trace_smul,map_smul,map_smul,Matrix.smul_mulVec,dotProduct_smul,
    Matrix.trace_mul_comm,Matrix.trace_single_mul,one_smul,channelPin_gram,marginal_unit]

#print axioms marginal_unit
#print axioms marginal_pin
end Phase.Radius.Slot
