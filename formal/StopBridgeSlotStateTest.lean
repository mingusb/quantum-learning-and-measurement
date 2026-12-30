import StopBridgeSlotEquivalence
import StopBridgeStateUpper
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius.Slot
open Phase.UnitaryMemory Phase.Operations

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

variable {U : Mat D} {F : Operation (Slots m D) B} {H : B → Mat (Slots m D)}

omit [DecidableEq D] [DecidableEq B] [DecidableEq ι] in
theorem stack_action (Q : ι → Matrix B (Slots m D) ℂ) (C : Mat (Slots m D)) :
    ((channelStack Q)ᴴ * channelStack Q * C).trace = (applyK Q C).trace := by
  rw [channelStack_gram,Matrix.sum_mul,Matrix.trace_sum,applyK_eval,Matrix.trace_sum]
  exact sum_congr rfl fun i _ => (Matrix.trace_mul_cycle (Q i) C (Q i)ᴴ).symm

omit [DecidableEq B] [DecidableEq ι] in
theorem state_test_iff (Q : ι → Matrix B (Slots m D) ℂ) :
    JointTester (fun _ : Unit => (channelStack Q)ᴴ * channelStack Q) ↔
      StateExperiment (applyK Q) := by
  constructor
  · intro h
    refine ⟨applyK_complete _,fun C hc => ?_⟩
    have hh := h.normalized C hc
    rw [Fintype.sum_unique,stack_action] at hh
    exact hh
  intro h
  refine ⟨fun _ => Matrix.posSemidef_conjTranspose_mul_self _,fun C hc => ?_⟩
  rw [Fintype.sum_unique,stack_action,h.mass C hc]

omit [DecidableEq ι] [DecidableEq D] [DecidableEq B] [Fintype B] in
theorem stack_state (Q : ι → Matrix B (Slots m D) ℂ) (V : Mat D) :
    state (channelStack Q) V = original (applyK Q) V := by
  rw [state,original,applyK_eval,product_outer]
  ext i j
  rw [omitEnv_apply,Matrix.sum_apply]
  refine sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]
  rfl

theorem StateExperiment.as_test (hf : StateExperiment F) :
    ∃ (ι : Type) (_ : Fintype ι) (K : Matrix (B × ι) (Slots m D) ℂ),
      JointTester (fun _ : Unit => Kᴴ * K) ∧ state K = original F := by
  obtain ⟨Q,rfl⟩ := kraus hf.complete.positive
  exact ⟨_,inferInstance,channelStack Q,(state_test_iff Q).mpr hf,funext (stack_state Q)⟩

#print axioms state_test_iff
#print axioms stack_state
#print axioms StateExperiment.as_test
end Phase.Radius.Slot
