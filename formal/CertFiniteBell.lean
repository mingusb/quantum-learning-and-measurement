import CertFinitePure

/-!
# Bell tests in unscaled Choi coordinates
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

open QuantumLearning.CombFactor (foldTrace traceOut)
def bell (A : Mat D) := (Fintype.card D : ℂ)⁻¹ • choiOp A

theorem ket_pair (A X : Mat D) :
    star (choiKet A) ⬝ᵥ choiKet X = (Aᴴ*X).trace := by
  rw [← trace_transpose,← fold_kets,foldTrace,trace_vecMulVec,dotProduct_comm]

omit [DecidableEq D] in
theorem bell_psd (A : Mat D) : (bell A).PosSemidef :=
  (posSemidef_vecMulVec_self_star _).smul (by positivity)

theorem bell_product (A X : Mat D) :
    bell A * bell X = ((Aᴴ*X).trace / (Fintype.card D : ℂ)) •
      ((Fintype.card D : ℂ)⁻¹ • vecMulVec (choiKet A) (star (choiKet X))) := by
  rw [bell,bell,Matrix.smul_mul,Matrix.mul_smul,choiOp,choiOp,vecMulVec_mul_vecMulVec,
    vecMulVec_smul,ket_pair,smul_smul,smul_smul,smul_smul]
  congr 1
  ring

variable [Nonempty D]

theorem bell_trace (ha : Aᴴ*A=1) : (bell A).trace = 1 := by
  rw [bell,trace_smul,choiOp,trace_vecMulVec,dotProduct_comm,ket_pair,ha,trace_one,
    smul_eq_mul,inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)]

theorem bell_idem (ha : Aᴴ*A=1) : bell A * bell A = bell A := by
  rw [bell_product,ha,trace_one,div_self (by exact_mod_cast Fintype.card_ne_zero),one_smul]
  rfl

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.ket_pair
#print axioms Phase.Certification.Finite.bell_psd
#print axioms Phase.Certification.Finite.bell_product
#print axioms Phase.Certification.Finite.bell_trace
#print axioms Phase.Certification.Finite.bell_idem

