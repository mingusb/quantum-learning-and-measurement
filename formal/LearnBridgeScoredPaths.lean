import LearnBridgeStoredPaths

/-!
# Summing the Wick coefficients with an arbitrary tested system word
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

def source : Receiver ι ℂ G where
  input := 0
  initial := by simp
  observe := 0
  contraction := by simp
  field _ _ := 0
  strong _ := stronglyMeasurable_const
  hermitian _ _ := IsSelfAdjoint.zero _
  small _ _ := by simp
  strength := A.strength
  nonneg := A.nonneg
  total := A.total

def iterate (f : List (Stamp ι) → ℂ) (n : ℕ) := ((source A).advance P)^[n] f

def term (f : List (Stamp ι) → ℂ) (n : ℕ) := iterate A P f n [] / (n.factorial : ℂ)

def score (f : List (Stamp ι) → ℂ) := ∑' n, term A P f n

theorem iterate_zero (n : List (Stamp ι)) : iterate A P f 0 n = f n := rfl

theorem iterate_succ (n : ℕ) :
    iterate A P f (n+1) = (source A).advance P (iterate A P f n) :=
  Function.iterate_succ_apply' _ _ _

theorem iterate_test (hf : Tested f B) (n : ℕ) :
    Tested (iterate A P f n) (B * Receiver.growth M G ^ n) := by
  induction n with
  | zero => rw [pow_zero,mul_one]; exact hf
  | succ n ih =>
    rw [iterate_succ,pow_succ',mul_left_comm]
    exact (source A).advance_test P ih

theorem term_bound (hf : Tested f B) (n : ℕ) :
    ‖term A P f n‖ ≤ majorant B (Receiver.growth M G) n := by
  rw [term,norm_div,Complex.norm_natCast,majorant,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((iterate_test A P hf n).bounded _) (by positivity)

theorem series (hf : Tested f B) : Summable (term A P f) :=
  Summable.of_norm_bounded (majorant_sum _ _).summable (term_bound A P hf)

theorem score_bound (hf : Tested f B) :
    ‖score A P f‖ ≤ B * Real.exp (Receiver.growth M G) :=
  (series A P hf).hasSum.norm_le_of_bounded (majorant_sum _ _) (term_bound A P hf)

theorem score_receiver (R : Receiver ι H G) (he : A.strength = R.strength) :
    score A P R.word = R.response P := by
  have hh : (source A).advance P = R.advance P := by
    funext φ l
    simp only [Receiver.advance,Receiver.charge,source,he]
  simp only [score,Receiver.response,term,Receiver.term,iterate,Receiver.raw,hh]

#print axioms series
#print axioms score_bound
#print axioms score_receiver

end During
end Wick
end QuantumLearning.Stationary
