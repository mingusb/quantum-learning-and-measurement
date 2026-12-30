import CertFiniteExact
import ResetBridgeDiamondEcho
import EchoDistance
import CertTrace
import UnitAmpChoi

/-!
# Rejection of a pure state is unchanged by subtracting any scalar from a Kraus operator
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open UnitaryMemory
open QuantumLearning.Block.Lower (traceNorm trace_dual traceNorm_nonneg)
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

omit [DecidableEq D] in
theorem project_outer (x : D → ℂ) (ht : (vecMulVec x (star x)).trace = 1) :
    vecMulVec x (star x) * vecMulVec x (star x) = vecMulVec x (star x) := by
  rw [trace_vecMulVec,dotProduct_comm] at ht
  rw [vecMulVec_mul_vecMulVec,ht,one_smul]

theorem remove_scalar (A : Mat D) (hX : X*X=X) (c : ℂ) :
    rp (1-X) ((A-c • 1) * X * (A-c • 1)ᴴ) = rp (1-X) (A * X * Aᴴ) := by
  have h : (1-X)*((A-c • 1)*X) = (1-X)*(A*X) := by
    rw [Matrix.sub_mul A,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_smul,
      Matrix.sub_mul 1 X X,Matrix.one_mul,hX,sub_self,smul_zero,sub_zero]
  have he : ((1-X)*(A*X)).trace = 0 := by
    rw [trace_mul_cycle',← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hX, sub_self,
      Matrix.zero_mul,trace_zero]
  change (((1-X) * ((A-c • 1)*X*(A-c • 1)ᴴ)).trace).re = _
  rw [← Matrix.mul_assoc,h,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,
    Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,trace_sub,trace_smul,he,smul_zero,
    sub_zero,Matrix.mul_assoc]
  rfl

theorem project_at_most (hp : X.PosSemidef) (hy : Y.PosSemidef) :
    rp (1-X) Y ≤ Y.trace.re := by
  have h := rp_nonneg hp hy
  unfold rp at *
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re]
  exact sub_le_self _ h

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.project_outer
#print axioms Phase.Certification.Finite.remove_scalar
#print axioms Phase.Certification.Finite.project_at_most

