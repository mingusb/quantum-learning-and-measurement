import LearnBridgeStationaryEscape
import LearnBridgeDetectorTrace
import LearnBridgeCalibrationClass

/-!
# Domination of measurable detector records by a multiple of the trace measure
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

open QuantumLearning.Control.Readout (Detector effect)
open QuantumLearning.Control (majorant majorant_sum)
open Calibration

variable {G : ℝ} {X : Type} {D : X → Spectrum ι M} {P Q : Spectrum ι M} {r : ℝ}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {Ω : Type} [MeasurableSpace Ω] {μ : X → Measure Ω}

namespace Receiver
variable (R : Receiver ι H G) (P : Spectrum ι M)

theorem word_observe (l : List (Stamp ι)) : ‖R.word l‖ ≤ ‖R.observe‖ := by
  have hm : middle ι ∈ sorted (l ++ [middle ι]) := by simp [sorted]
  obtain ⟨a,b,h⟩ := List.append_of_mem hm
  rw [word,value,h,product_append,product_cons]
  refine (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) R.initial).trans ?_)
  rw [apply_mul,apply_mul]
  refine ((R.product a).le_of_opNorm_le (R.product_bound a) _).trans ?_
  rw [one_mul]
  change ‖R.observe (R.product b R.input)‖ ≤ _
  refine (R.observe.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  exact ((R.product b).le_of_opNorm_le (R.product_bound b) _).trans
    ((one_mul _).le.trans R.initial)

theorem raw_observe (n : ℕ) :
    Tested (R.raw P n) (growth M G^n * ‖R.observe‖) := by
  induction n with
  | zero =>
    rw [raw_zero,pow_zero,one_mul]
    exact ⟨R.word_regular,R.word_symmetric,R.word_observe⟩
  | succ n ih =>
    rw [raw_succ,pow_succ',mul_assoc]
    exact R.advance_test P ih

theorem response_observe :
    ‖R.response P‖ ≤ ‖R.observe‖ * Real.exp (growth M G) := by
  refine (R.term_summable P).hasSum.norm_le_of_bounded (majorant_sum _ _) ?_
  intro n
  rw [term,norm_div,Complex.norm_natCast,majorant,← mul_div_assoc,mul_comm ‖R.observe‖]
  exact div_le_div_of_nonneg_right ((R.raw_observe P n).bounded _) (by positivity)

def observeEvent (A : H →L[ℂ] F) (h : ‖A‖ ≤ 1) : Receiver ι H G :=
  { R with
    observe := effect A
    contraction := by
      rw [effect,ContinuousLinearMap.norm_adjoint_comp_self]
      exact (mul_le_of_le_one_right (norm_nonneg _) h).trans h }

theorem observe_positive (A : H →L[ℂ] F) (h : ‖A‖ ≤ 1) :
    (R.observeEvent A h).observe.IsPositive :=
  A.isPositive_adjoint_comp_self

theorem event_bound [FiniteDimensional ℂ H] (L : Detector Ω H F)
    {s : Set Ω} (hs : MeasurableSet s) :
    ((R.observeEvent (L.branch s) (L.small hs)).response P).re ≤
      (∑ i, ‖L.branch s (stdOrthonormalBasis ℂ H i)‖^2) * Real.exp (growth M G) := by
  refine (Complex.re_le_norm _).trans (((R.observeEvent _ _).response_observe P).trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  change ‖effect (L.branch s)‖ ≤ _
  rw [effect,ContinuousLinearMap.norm_adjoint_comp_self,← sq]
  exact QuantumLearning.Control.Readout.Detector.opNorm_trace _ _

#print axioms response_observe
#print axioms event_bound

end Receiver
end Wick
end QuantumLearning.Stationary
