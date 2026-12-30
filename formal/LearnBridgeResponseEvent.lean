import LearnBridgeSlicedReceiver

/-!
# Closing a path against a local contraction and matching the event of a receiver
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace During

open Control.Readout (Detector effect state)
open Control.Feedback (Instrument)
open scoped Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {G B C a b c : ℝ} {L K : List (Stamp ι)} {d : Bool} {P Q : Spectrum ι M}

open Control (majorant majorant_sum)
open Readout (Budget)
variable (A : Budget ι G) (P : Spectrum ι M) {f g : List (Stamp ι) → ℂ}

def value (R : Hold ι H) := (score A P R.test).re

omit [CompleteSpace H] in
theorem value_bound (R : Hold ι H) :
    value A P R ≤ R.cap^2 * Real.exp (Receiver.growth M G) :=
  (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (score_bound A P R.tested))

omit [CompleteSpace F] in
theorem step_bound (R : Hold ι H) (S : Program ι H) (a b : ℝ) (L : H →L[ℂ] F) :
    value A P ((R.advance S a b).push L) ≤
      ‖L‖^2 * (R.cap^2 * Real.exp (Receiver.growth M G)) := by
  refine (value_bound A P _).trans_eq ?_
  change (‖L‖ * R.cap)^2 * _ = _
  rw [mul_pow,mul_assoc]

theorem receiver_value (R : Receiver ι H G) (B : H →L[ℂ] F)
    (hs : A.strength = R.strength) (he : R.observe = effect B) :
    value A P (((Hold.start R.input).advance (program R) 0 1).push B) =
      (R.response P).re := by
  rw [value,← score_receiver A P R hs]
  apply congrArg Complex.re
  refine score_congr A P fun l hl => ?_
  rw [receiver_word R hl,he]
  exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

namespace Program
variable (S : Program ι H) {u : H}

def receiver (hu : ‖u‖ = 1) (B : H →L[ℂ] F) (hb : ‖B‖ ≤ 1) : Receiver ι H G where
  input := u
  initial := hu.le
  observe := effect B
  contraction := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans hb
  field := S.field
  strong := S.strong
  hermitian := S.hermitian
  small := S.small
  strength := A.strength
  nonneg := A.nonneg
  total := A.total

theorem event_eq (hu : ‖u‖ = 1) (B : H →L[ℂ] F) (hb : ‖B‖ ≤ 1) :
    value A P (((Hold.start u).advance S 0 1).push B) =
      ((S.receiver A hu B hb).response P).re :=
  receiver_value A P (S.receiver A hu B hb) B rfl rfl

theorem event_gap [FiniteDimensional ℂ H] (hu : ‖u‖ = 1)
    (B : H →L[ℂ] F) (hb : ‖B‖ ≤ 1) (Q : Spectrum ι M) :
    |value A P (((Hold.start u).advance S 0 1).push B) -
      value A Q (((Hold.start u).advance S 0 1).push B)| ≤ eventDistance G P Q := by
  rw [S.event_eq A P hu B hb,S.event_eq A Q hu B hb]
  exact (S.receiver A hu B hb).le_eventDistance hu B.isPositive_adjoint_comp_self P Q

#print axioms value_bound
#print axioms receiver_value
#print axioms event_gap

end Program
end During
end Wick
end QuantumLearning.Stationary
