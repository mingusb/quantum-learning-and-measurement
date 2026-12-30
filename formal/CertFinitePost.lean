import CertFiniteSingle
import EchoChannelReplacement
import EchoChannelCap

/-!
# Postcomposition with the known target inverse in Choi coordinates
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

variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

variable {F : Matrix D T ℂ}
open Module (finrank)
open QuantumLearning.CombFactor (act_mul)
variable {V : Matrix D J ℂ} {K : κ → Mat D} {r : Ket D}

variable {ρ : Mat (Lab J)} {o : Aux D → Lab J}

variable {C : Mat (D × D)} {ε : ℝ} {t : ℕ}

variable {U : Mat D}

theorem send_identity (C : Mat (D × D)) :
    echoAmplified C (choiOp 1) = C := by
  ext i j
  simp [echoAmplified,choiOp,choiKet,Matrix.vecMulVec_apply,Matrix.one_apply]

theorem target_identity (X : Mat (D × D)) : channelTarget (1:Mat D) X = X := by
  rw [channelTarget,tail_one,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

theorem compose_single (U A : Mat D) :
    channelTarget U (choiOp A) = choiOp (U*A) := by
  have he := channelTarget_compose U A (choiOp (1:Mat D))
  rw [← cert_choi_apply,← cert_choi_apply A,send_identity,send_identity] at he
  exact he.symm

theorem compose_sum (U : Mat D) (Z : κ → Mat (D × D)) :
    channelTarget U (∑ j, Z j) = ∑ j, channelTarget U (Z j) := by
  rw [channelTarget,Matrix.mul_sum,Matrix.sum_mul]
  rfl

theorem compose_choi (U : Mat D) (K : κ → Mat D) :
    channelTarget U (∑ j, choiOp (K j)) = ∑ j, choiOp (U*K j) := by
  simp only [compose_sum,compose_single]

theorem compose_eval (hc : Channel C) (U : Mat D) (X : Mat (D × D)) :
    echoAmplified (channelTarget U C) X = channelTarget U (echoAmplified C X) := by
  obtain ⟨K,hk,rfl⟩ := unitAmp_choi_decomposition hc
  rw [compose_choi,cert_choi_amplify,cert_choi_amplify]
  change (∑ j, channelTarget (U*K j) X) = channelTarget U (∑ j, channelTarget (K j) X)
  simp only [channelTarget_compose,compose_sum]

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.send_identity
#print axioms Phase.Certification.Finite.target_identity
#print axioms Phase.Certification.Finite.compose_single
#print axioms Phase.Certification.Finite.compose_sum
#print axioms Phase.Certification.Finite.compose_choi
#print axioms Phase.Certification.Finite.compose_eval

