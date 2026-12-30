import LearnBridgeBranchPrograms

/-!
# Finite coherent implementation of a selected event after any prefix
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
open Readout (Budget)
open Control.Feedback (Stack exitAt enter branches exit_branches branches_small multiplex small_comp)
open Control.Probe (Op)
variable {I : Type} [Fintype I]

structure Witness (ι H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  R : Type
  Y : Type
  [normR : NormedAddCommGroup R]
  [innerR : InnerProductSpace ℂ R]
  [completeR : CompleteSpace R]
  [finiteR : FiniteDimensional ℂ R]
  [normY : NormedAddCommGroup Y]
  [innerY : InnerProductSpace ℂ Y]
  [completeY : CompleteSpace Y]
  embed : H →ₗᵢ[ℂ] R
  system : Program ι R
  accept : R →L[ℂ] Y
  small : ‖accept‖ ≤ 1

attribute [instance] Witness.normR Witness.innerR Witness.completeR Witness.finiteR
  Witness.normY Witness.innerY Witness.completeY

namespace Witness
variable (D : Witness ι H) (A : Budget ι G) (P : Spectrum ι M) (l r : ℝ) (v : Hold ι H)

def close := (((v.push D.embed.toContinuousLinearMap).advance D.system l r).push D.accept)

def run := value A P (D.close l r v)

def single [FiniteDimensional ℂ H] (S : Program ι H)
    (B : H →L[ℂ] F) (hb : ‖B‖ ≤ 1) : Witness ι H where
  R := H
  Y := F
  embed := LinearIsometry.id
  system := S
  accept := B
  small := hb

theorem single_run [FiniteDimensional ℂ H] (S : Program ι H)
    (B : H →L[ℂ] F) (hb : ‖B‖ ≤ 1) :
    (single S B hb).run A P l r v = value A P ((v.advance S l r).push B) := rfl

omit [CompleteSpace H] [Fintype ι] in
theorem cap_le : (D.close l r v).cap ≤ v.cap := by
  change ‖D.accept‖ * (‖D.embed.toContinuousLinearMap‖ * v.cap) ≤ v.cap
  have hr := (D.embed.norm_toContinuousLinearMap_le)
  exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) v.nonnegative) D.small).trans
    (mul_le_of_le_one_left v.nonnegative hr)

omit [CompleteSpace H] in
theorem run_bound : D.run A P l r v ≤ v.cap^2 * Real.exp (Receiver.growth M G) :=
  (value_bound A P _).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (D.close l r v).nonnegative (D.cap_le l r v) _)
    (Real.exp_pos _).le)

omit [CompleteSpace H] in
theorem event_gap {u : H} (hu : ‖u‖ = 1) (Q : Spectrum ι M) :
    |D.run A P 0 1 (Hold.start u) - D.run A Q 0 1 (Hold.start u)| ≤ eventDistance G P Q :=
  D.system.event_gap A P ((D.embed.norm_map u).trans hu) D.accept D.small Q

#print axioms single_run
#print axioms run_bound
#print axioms event_gap

end Witness
end During
end Wick
end QuantumLearning.Stationary
