import LearnBridgeSliceSplit

/-!
# The two conditional amplitudes left by a history of local operations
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

structure Hold (ι H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  ket : Bool → List (Stamp ι) → H
  cap : ℝ
  nonnegative : 0 ≤ cap
  bounded : ∀ d L, ‖ket d L‖ ≤ cap
  strong : ∀ {Y : Type} [MeasurableSpace Y] (d : Bool),
    RegularOn (fun _ : Y => ket d)

namespace Hold
variable (R : Hold ι H)

def start (x : H) : Hold ι H where
  ket _ _ := x
  cap := ‖x‖
  nonnegative := norm_nonneg _
  bounded _ _ := le_rfl
  strong _ _ := stronglyMeasurable_const

def push (A : H →L[ℂ] F) : Hold ι F where
  ket d L := A (R.ket d L)
  cap := ‖A‖ * R.cap
  nonnegative := mul_nonneg (norm_nonneg _) R.nonnegative
  bounded d L := (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (R.bounded d L) (norm_nonneg _))
  strong d l := A.continuous.comp_stronglyMeasurable (R.strong d l)

def advance (S : Program ι H) (a b : ℝ) : Hold ι H where
  ket d L := S.slice d a b L (R.ket d L)
  cap := R.cap
  nonnegative := R.nonnegative
  bounded d L := ((S.slice d a b L).le_of_opNorm_le (S.slice_small d a b L) _).trans
    (by rw [one_mul]; exact R.bounded d L)
  strong d l := (show Continuous (fun z : Operator H × H => z.1 z.2) by fun_prop).comp_stronglyMeasurable
    ((S.slice_regular d a b l).prodMk (R.strong d l))

def terminal (l : List (Stamp ι)) := inner ℂ (R.ket false l) (R.ket true l)
def test (l : List (Stamp ι)) := R.terminal (sorted l)

omit [CompleteSpace H] [Fintype ι] in
theorem regular {Y : Type} [MeasurableSpace Y] : RegularOn (fun _ : Y => R.terminal) :=
  fun l => (R.strong false l).inner (R.strong true l)

omit [CompleteSpace H] in
theorem tested : Tested R.test (R.cap^2) := by
  refine ⟨fun {Y} _ => (R.regular (Y := Y)).ordered,
    fun h => congrArg R.terminal (sorted_perm h),fun l => ?_⟩
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul (R.bounded _ _) (R.bounded _ _)
    (norm_nonneg _) R.nonnegative).trans_eq (sq _).symm)

#print axioms push
#print axioms advance
#print axioms tested

end Hold
end During
end Wick
end QuantumLearning.Stationary
