import CertFiniteBell

/-!
# The two Bell output projections and their common transition probability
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

def transition (A X : Mat D) := ‖(Aᴴ * X).trace / (Fintype.card D : ℂ)‖^2

omit [DecidableEq D] in
theorem transfer_conj (A X : Mat D) :
    (Xᴴ * A).trace / (Fintype.card D : ℂ) =
     conj ((Aᴴ * X).trace / (Fintype.card D : ℂ)) := by
  rw [map_div₀,map_natCast,← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,
    conjTranspose_conjTranspose]

omit [DecidableEq D] in
theorem transfer_symm (A X : Mat D) : transition X A = transition A X := by
  rw [transition,transition,transfer_conj,Complex.norm_conj]

theorem bell_overlap (A X : Mat D) : (bell A * bell X).trace = ↑(transition A X) := by
  rw [bell_product,trace_smul,trace_smul,trace_vecMulVec,dotProduct_comm,ket_pair,
    smul_eq_mul,smul_eq_mul,inv_mul_eq_div,transfer_conj A X,transition,Complex.ofReal_pow,
    Complex.mul_conj']

theorem bell_sandwich (A X : Mat D) :
    bell A * bell X * bell A = (transition A X : ℂ) • bell A := by
  rw [bell_product,Matrix.smul_mul,Matrix.smul_mul,bell,Matrix.mul_smul,choiOp,
    vecMulVec_mul_vecMulVec,vecMulVec_smul,ket_pair]
  simp only [smul_smul,transition,Complex.ofReal_pow,← Complex.mul_conj']
  rw [← transfer_conj]
  congr 1
  ring

theorem receive_bell (C : Mat (D × D)) :
    echoAmplified C (bell 1) = (Fintype.card D : ℂ)⁻¹ • C := by
  ext i j
  simp [echoAmplified, bell, choiOp, choiKet, Matrix.vecMulVec_apply, Matrix.one_apply, mul_comm]

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.transfer_conj
#print axioms Phase.Certification.Finite.transfer_symm
#print axioms Phase.Certification.Finite.bell_overlap
#print axioms Phase.Certification.Finite.bell_sandwich
#print axioms Phase.Certification.Finite.receive_bell

