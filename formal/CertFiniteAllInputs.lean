import CertFiniteReject

/-!
# A dimension-free bound in terms of a sum of squared deviations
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

open QuantumLearning.Reset.Testing.Diamond (echo_pure)

theorem ideal_bell (D : Type) [Fintype D] [DecidableEq D] :
    Channel (choiOp (1:Mat D)) := unitary_channel _ (ideal_unitary D)

theorem ideal_apply (X : Mat (D × D)) : echoAmplified (choiOp 1) X = X := by
  rw [cert_choi_apply,channelTarget,tail_one,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

theorem arbitrary_centers [Nonempty D] {C : Mat (D × D)} (hc : Channel C)
    (K : κ → Mat D) (hk : ∑ j, (K j)ᴴ*K j = 1) (he : C = ∑ j, choiOp (K j))
    (c : κ → ℂ) :
    echoHalfDiamond C (choiOp 1)^2 ≤
    ∑ j, ((K j-c j • 1)ᴴ * (K j-c j • 1)).trace.re := by
  obtain ⟨x,ht,hu⟩ := echo_pure (ideal_bell D) hc
  rw [he,cert_choi_amplify,ideal_apply] at hu
  rw [← he] at hu
  let P := vecMulVec x (star x)
  have hp := posSemidef_vecMulVec_self_star x
  have hm := (channelAmplify_trace hk P).trans ht
  have hi := trace_overlap (channelAmplify_positive K hp) hp hm ht
  rw [← rp_complement _ hm,rp_comm,hu] at hi
  refine hi.trans ?_
  change rp (1-P) (∑ j, channelTarget (K j) P) ≤ _
  rw [rp_sum_right]
  exact Finset.sum_le_sum fun j _ => tail_cut x ht (K j) (c j)

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.ideal_bell
#print axioms Phase.Certification.Finite.ideal_apply
#print axioms Phase.Certification.Finite.arbitrary_centers

