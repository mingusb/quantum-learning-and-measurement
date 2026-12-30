import EchoChannelTrace

/-!
# Uniform trace distance in the presence of a reference

The same input, with any reference, is sent through the original
isometry and through the Kraus family with its distinguished success
branch. The estimate is homogeneous on all matrices, including
non-Hermitian matrices tested in the diamond norm.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

open QuantumLearning.Block.Lower (traceNorm_nonneg)

variable {a h r k ι : Type} [Fintype a] [DecidableEq a] [Fintype h] [DecidableEq h]
  [Fintype r] [DecidableEq r] [Fintype k] [Fintype ι]

def channelTarget (T : Matrix h a ℂ) (X : Mat (a × r)) : Mat (h × r) :=
  channelTail (r := r) T * X * (channelTail (r := r) T)ᴴ

def channelAmplify (R : ι → Matrix h a ℂ) (X : Mat (a × r)) : Mat (h × r) :=
  channelMap (fun i => channelTail (r := r) (R i)) X

omit [DecidableEq a] [DecidableEq h] [Fintype h] in
lemma channelTarget_pure (T : Matrix h a ℂ) (x : Ket (a × r)) :
    channelTarget T (outerKet x) = outerKet (act (channelTail T) x) := by
  simp only [channelTarget, outerKet, act, WithLp.ofLp_toLp, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.star_mulVec]

omit [DecidableEq h] in
theorem channelAmplify_trace {R : ι → Matrix h a ℂ}
    (hr : ∑ i, (R i)ᴴ * R i = 1) (X : Mat (a × r)) :
    (channelAmplify R X).trace = X.trace :=
  channelMap_trace (channelTail_complete hr) X

omit [Fintype h] [DecidableEq h] [DecidableEq a] in
theorem channelAmplify_positive (R : ι → Matrix h a ℂ) {X : Mat (a × r)}
    (hx : X.PosSemidef) : (channelAmplify R X).PosSemidef :=
  channelMap_positive _ hx

omit [DecidableEq h] [Fintype a] in
lemma channelRest_gram {R : Option k → Matrix h a ℂ} (hr : ∑ i, (R i)ᴴ * R i = 1) :
    ∑ j, (R (some j))ᴴ * R (some j) = 1 - (R none)ᴴ * R none := by
  rw [Fintype.sum_option] at hr
  rw [← hr, add_sub_cancel_left]

theorem channelRest_traceNorm {R : Option k → Matrix h a ℂ}
    (hr : ∑ i, (R i)ᴴ * R i = 1) (X : Mat (a × r)) :
    channelTraceNorm (channelAmplify (fun i => R (some i)) X) ≤
      ‖1 - (R none)ᴴ * R none‖ * channelTraceNorm X := by
  have hh := channelMap_traceNorm (fun i => channelTail (r := r) (R (some i))) X
  simp only [channelTail_gram, channelTail_sum, channelRest_gram hr] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (channelTail_norm r _) (traceNorm_nonneg _))

theorem channelAmplify_error {R : Option k → Matrix h a ℂ} {T : Matrix h a ℂ}
    (hr : ∑ i, (R i)ᴴ * R i = 1) (ht : Tᴴ * T = 1) (X : Mat (a × r)) :
    channelTraceNorm (channelTarget T X - channelAmplify R X) / 2 ≤
      (‖R none - T‖ + ‖1 - (R none)ᴴ * R none‖ / 2) * channelTraceNorm X := by
  have hp : (1 - (R none)ᴴ * R none).PosSemidef := by
    rw [← channelRest_gram hr]
    exact Matrix.posSemidef_sum _ fun _ _ => posSemidef_conjTranspose_mul_self _
  have hs := channel_norm_le (echo_contract hp)
  have h₁ := channel_success_traceNorm
    ((channelTail_norm r T).trans (channel_iso_norm ht))
    ((channelTail_norm r (R none)).trans hs) X
  rw [← channelTail_sub] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (channelTail_norm r _) (by norm_num)) (traceNorm_nonneg X))
  have h₃ := channelTraceNorm_remainder (channelTarget T X) (channelTarget (R none) X)
    (channelAmplify (fun i => R (some i)) X)
  have h₄ := h₃.trans (add_le_add h₂ (channelRest_traceNorm hr X))
  have he : channelAmplify R X =
      channelTarget (R none) X + channelAmplify (fun i => R (some i)) X := by
    rw [channelAmplify, channelMap, Fintype.sum_option]
    rfl
  rw [he]
  exact (div_le_div_of_nonneg_right h₄ (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

#print axioms channelAmplify_trace
#print axioms channelAmplify_positive
#print axioms channelAmplify_error

end Phase.UnitaryMemory
