import CertFiniteTrials
import StopBridgeArcRate

/-!
# Sharp qubit confidence at every positive integer budget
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

open Real
open Integrated.Arc (rate)

theorem confidence_cut {b η : ℝ} (hb : 0 < b) (hη : 0 < η) (hη' : η < 1) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 1 + log (1/η) / b ∧ exp (-(n*b)) ≤ η := by
  have hp := log_pos ((one_lt_div hη).mpr hη')
  refine ⟨⌈log (1/η) / b⌉₊, Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · rw [add_comm]; exact (Nat.ceil_lt_add_one (by positivity)).le
  · have hl := (div_le_iff₀ hb).mp (Nat.le_ceil (log (1/η)/b))
    rw [one_div,log_inv] at hl ⊢
    exact (exp_le_exp.mpr (neg_le.mp hl)).trans_eq (exp_log hη)

theorem unitary_qubit (hd : Fintype.card D = 2) {ε : ℝ} (he : 0 < ε) (he' : ε < 1)
    (ha : Aᴴ*A=1) (hp : ε ≤ echoHalfDiamond (choiOp A) (choiOp 1)) (n : ℕ) :
    accepts (choiOp A)^n ≤ exp (-(n*rate ε)) := by
  have hg : 0 < 1-ε^2 := by nlinarith
  rw [rate,one_div,log_inv,mul_neg,neg_neg,Real.exp_natCast_mul,Real.exp_log hg]
  exact exact_trials hd ha he.le hp _

theorem uniform_qubit (hd : Fintype.card D = 2) {ε η : ℝ}
    (he : 0 < ε) (he' : ε < 1) (hη : 0 < η) (hη' : η < 1) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 1 + log (1/η) / rate ε ∧
      ∀ U : Mat D, Uᴴ*U=1 → ε ≤ echoHalfDiamond (choiOp U) (choiOp 1) →
        accepts (choiOp U)^n ≤ η := by
  have hm : 0 < rate ε := log_pos ((one_lt_div (by nlinarith : 0 < 1-ε^2)).mpr (by nlinarith))
  obtain ⟨n,h,hb,hc⟩ := confidence_cut hm hη hη'
  exact ⟨n,h,hb,fun _ ha hp => (unitary_qubit hd he he' ha hp n).trans hc⟩

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.confidence_cut
#print axioms Phase.Certification.Finite.unitary_qubit
#print axioms Phase.Certification.Finite.uniform_qubit

