import CertFiniteNoise
import BlockTraceTests

/-!
# The diamond distance of a unitary channel from the identity
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open UnitaryMemory
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

open QuantumLearning.Block.Lower (traceNorm trace_dual traceNorm_nonneg)

theorem commutator (ha : Aᴴ*A=1) (ht : ‖Y‖ ≤ 1) (c : ℂ) :
    ‖Aᴴ * Y * A - Y‖ ≤ 2 * ‖A - c • 1‖ := by
  let B := A - c • (1:Mat D)
  have he : Aᴴ * Y * A - Y = Aᴴ * (Y * B - B * Y) := by
    unfold B
    rw [Matrix.mul_sub Y,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,
      Matrix.one_mul,sub_sub_sub_cancel_right,Matrix.mul_sub,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,ha,Matrix.one_mul]
  rw [he]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (show ‖Aᴴ‖ ≤ 1 by rw [l2_opNorm_conjTranspose]; exact echo_op_unitary ha)).trans ?_)
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ht))
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ht)))

theorem commutator_trace (ha : Aᴴ*A=1) (X : Mat D) (c : ℂ) :
    traceNorm (A*X*Aᴴ-X) ≤ 2*‖A-c • 1‖*traceNorm X := by
  obtain ⟨M,hm,he⟩ := trace_dual (A*X*Aᴴ-X)
  have h : QuantumLearning.Block.Lower.pair M (A*X*Aᴴ-X) =
      QuantumLearning.Block.Lower.pair (Aᴴ*M*A-M) X := by
    rw [QuantumLearning.Block.Lower.pair_sub,channel_pair_push]
    simp only [QuantumLearning.Block.Lower.pair,Matrix.sub_mul,trace_sub,Complex.sub_re]
  rw [← he,h]
  exact (channel_pair_estimate _ _).trans
    (mul_le_mul_of_nonneg_right (commutator ha hm c) (traceNorm_nonneg _))

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.commutator
#print axioms Phase.Certification.Finite.commutator_trace

