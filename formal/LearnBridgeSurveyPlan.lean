import LearnBridgeJointSamples

/-!
# A global two-batch survey indexed by its measured frame
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace Readout

open scoped Classical
open Calibration ProductTest Samples Bands Tuning

variable {G σ δ C r : ℝ} {J : ℕ} [Nonempty ι]
  (T : Tuning M G) (P : Spectrum ι M)

structure Plan where
  frame : Finset ℤ
  pilots : ℤ → ℕ
  multiplier : ℤ → ℝ

namespace Plan

def dyadic (σ δ : ℝ) (J : ℕ) : Plan where
  frame := Bands.frame J
  pilots n := countAt σ δ J (level n)
  multiplier n := stretch σ (level n)

variable (U : Plan)

abbrev Prelude (n : U.frame) := Outcomes (U.pilots n)
abbrev Stage (ι : Type) (n : U.frame) (w : U.Prelude n) :=
  Batch ι (repeats (U.multiplier n) w)
abbrev First := ∀ n : U.frame, U.Prelude n
abbrev Second (ι : Type) (w : U.First) := ∀ n : U.frame, U.Stage ι n (w n)
abbrev Record (ι : Type) := Transcript (U.Stage ι)

def initial (n : U.frame) : Law (U.Prelude n) :=
  iid (coin (T.rate P n)) (U.pilots n)

def additional (n : U.frame) (w : U.Prelude n) : Law (U.Stage ι n w) :=
  T.batch P n (repeats (U.multiplier n) w)

def firstLaw : Law U.First := independent (U.initial T P)

def secondLaw (w : U.First) : Law (U.Second ι w) :=
  independent (fun n => U.additional T P n (w n))

def survey : Law (U.Record ι) := rounds (U.initial T P) (U.additional T P)

def due (ι : Type) [Fintype ι] (w : U.First) :=
  ∑ n : U.frame, tickets ι (U.multiplier n) (w n)

def prepaid := ∑ n : U.frame, U.pilots n

theorem due_eq (ι : Type) [Fintype ι] (w : U.First) :
    U.due ι w = U.prepaid + ∑ n : U.frame,
      Fintype.card (Station ι) * repeats (U.multiplier n) (w n) := by
  simp only [due,tickets,prepaid,sum_add_distrib]

theorem prepaid_le (ι : Type) [Fintype ι] (w : U.First) : U.prepaid ≤ U.due ι w := by
  rw [U.due_eq]
  exact Nat.le_add_right _ _

def amount (w : U.Record ι) := U.due ι w.1

def table (w : U.Record ι) (n : U.frame) (i j : ι) :=
  T.estimate (empirical (w.2 n)) i j

def loss (w : U.Record ι) :=
  ∑ n : U.frame, ∑ i, ∑ j, ‖U.table T w n i j - P.mode i j n‖^4

omit [Nonempty ι] in
theorem loss_nonneg (w : U.Record ι) : 0 ≤ U.loss T P w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

theorem survey_avg (f : U.Record ι → ℝ) :
    (U.survey T P).avg f = (U.firstLaw T P).avg
      (fun w => (U.secondLaw T P w).avg (fun y => f ⟨w,y⟩)) :=
  rounds_avg _ _ _

#print axioms due_eq
#print axioms survey_avg

end Plan
end Readout
end Wick
end QuantumLearning.Stationary
