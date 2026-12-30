import CertFiniteCommutator

/-!
# Distance to any scalar matrix controls the error of a unitary channel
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

omit [Fintype D] in
theorem tail_one : channelTail (r := D) (1:Mat D) = 1 := one_kronecker_one

omit [Fintype D] in
theorem tail_scalar (c : ℂ) : channelTail (r := D) (c • (1:Mat D)) = c • 1 := by
  rw [channelTail,smul_kronecker,one_kronecker_one]

theorem scalar_bound (ha : Aᴴ*A=1) (c : ℂ) :
    echoHalfDiamond (choiOp A) (choiOp 1) ≤ ‖A-c • 1‖ := by
  apply csSup_le
  · have hz : traceNorm (0 : Mat (D × D)) ≤ 1 := by
      rw [QuantumLearning.Block.Lower.traceNorm,CFC.abs_of_nonneg _ le_rfl,Matrix.trace_zero,
        Complex.zero_re]
      exact zero_le_one
    exact ⟨_,0,hz,rfl⟩
  rintro _ ⟨X,hX,rfl⟩
  rw [cert_choi_apply,cert_choi_apply,channelTarget,channelTarget,tail_one,
    conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  have hi := commutator_trace (channelTail_iso ha) X c
  rw [← tail_scalar,← channelTail_sub] at hi
  have hh := (mul_le_of_le_one_right (by positivity) hX :
    2*‖channelTail (r := D) (A-c • 1)‖*traceNorm X ≤ 2*‖channelTail (r := D) (A-c • 1)‖)
  have hu := channelTail_norm D (A-c • 1)
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((hi.trans hh).trans (by rw [mul_comm _ (2:ℝ)]; exact mul_le_mul_of_nonneg_left hu (by norm_num)))

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.tail_one
#print axioms Phase.Certification.Finite.tail_scalar
#print axioms Phase.Certification.Finite.scalar_bound

