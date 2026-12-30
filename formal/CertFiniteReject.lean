import CertFiniteResidual

/-!
# A pure-input rejection bound in terms of Kraus residuals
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

open QuantumLearning.CombFactor (Ket act)
variable {κ : Type} [Fintype κ]

omit [DecidableEq D] in
theorem pure_unit (x : D → ℂ) (ht : (vecMulVec x (star x)).trace = 1) :
    ‖(WithLp.toLp 2 x : Ket D)‖ = 1 := by
  have h := outer_normal (WithLp.toLp 2 x : Ket D)
  rw [outerKet,WithLp.ofLp_toLp,ht] at h
  have he := congrArg Complex.re h
  rw [Complex.one_re,Complex.ofReal_re] at he
  nlinarith only [he,norm_nonneg (WithLp.toLp 2 x : Ket D)]

theorem tail_cut (x : D × D → ℂ) (ht : (vecMulVec x (star x)).trace = 1)
    (A : Mat D) (c : ℂ) :
    rp (1-vecMulVec x (star x)) (channelTarget A (vecMulVec x (star x))) ≤
      ((A-c • 1)ᴴ * (A-c • 1)).trace.re := by
  let u := (WithLp.toLp 2 x : Ket (D × D))
  have he : vecMulVec x (star x) = outerKet u := rfl
  rw [channelTarget,← remove_scalar _ (project_outer x ht) c,← tail_scalar,
    ← channelTail_sub,he]
  refine le_trans (project_at_most (outer_positive u)
    ((outer_positive u).mul_mul_conjTranspose_same _)) ?_
  change (channelTarget (A-c • 1) (outerKet u)).trace.re ≤ _
  rw [channelTarget_pure,outer_normal,Complex.ofReal_re]
  have hh := channelTail_eval (A-c • 1) u
  rw [show ‖u‖ = 1 from pure_unit x ht, mul_one] at hh
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hh 2) (operator_sq_trace _)

omit [DecidableEq D] in
theorem rp_sum_right (M : Mat D) (f : κ → Mat D) :
    rp M (∑ j, f j) = ∑ j, rp M (f j) := by
  simp only [rp,Finset.mul_sum,Matrix.trace_sum,Complex.re_sum]

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.pure_unit
#print axioms Phase.Certification.Finite.tail_cut
#print axioms Phase.Certification.Finite.rp_sum_right

