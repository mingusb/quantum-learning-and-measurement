import LearnBridgeDarkLiveSweep

/-!
# Parallel execution of the anchor, screening, pilot and reporting stages
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples
open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0:ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

open Bands Spectrum
variable {J ℓ l : ℕ} {S : Finset ℤ} {σ α β C : ℝ}

variable {K N p₀ : ℕ} {η : ℝ}

variable {F : ℤ → Feature ι}

variable {H : ℤ → Feature ι}

variable {a₀ m₀ i₀ : ℕ}

namespace Board
open Issue

variable (d₀ : Board ι M G s)
variable [Nonempty ι]
open Fleet

omit [Nonempty ι] in
theorem lo_no_pilot (n : d₀.lo) : (d₀.slot n).pre = 0 := by
  have h : ¬(s = 1 ∧ d₀.r ≠ 0) := fun he => (d₀.lo_mem n).2 (Or.inl he.1.le)
  rw [slot,Issue.order,ite_eq_right h]
  rfl

omit [Nonempty ι] in
theorem single_no_pilot (n : ℤ) (hm : d₀.m = 0) : (d₀.slot n).pre = 0 := by
  have h : ¬(s = 1 ∧ d₀.r ≠ 0) := fun he => d₀.ladder.feedback he.2 hm
  rw [slot,Issue.order,ite_eq_right h]
  rfl

theorem run_low :
    Routine (Hardware ι M G d₀.device) 1
      (fun P f => (d₀.survey P).avg fun x => f x (d₀.billEarly x)) :=
  Routine.family (U := fun i : d₀.lo => (d₀.slot i).Record ι)
    (fun i => (d₀.slot i).dummy ι)
    (fun i P => (d₀.slot i).law d₀.device d₀.tune P i)
    (fun i y => (d₀.slot i).price y)
    (fun i => (d₀.slot i).direct ι d₀.device d₀.tune i (d₀.lo_no_pilot i))

theorem run_late :
    Routine (Hardware ι M G d₀.device) (d₀.m+1)
      (fun P f => (d₀.last P).avg fun z => f z (d₀.billLate z)) :=
  Routine.family (U := fun i : d₀.hi => (d₀.slot i).Record ι)
    (fun i => (d₀.slot i).dummy ι)
    (fun i P => (d₀.slot i).law d₀.device d₀.tune P i)
    (fun i y => (d₀.slot i).price y)
    (fun i => (d₀.slot i).run ι d₀.device d₀.tune i _ (d₀.single_no_pilot i))

abbrev Verdict := d₀.hi → Prop

def verdict (x : d₀.Early) (y : d₀.Tests) (i : d₀.hi) :=
  Passed d₀.device d₀.tune (d₀.thresholdAt i) (d₀.reference x i) (y i)

omit [Nonempty ι] in
theorem run_tests :
    Shared (Hardware ι M G d₀.device) d₀.m
      (fun x P f => (d₀.testing P).avg fun y => f (d₀.verdict x y) (d₀.billTests x y)) :=
  Shared.family (U := fun i : d₀.hi => Sheet ι (d₀.stages i))
    (V := fun _ => Prop) (fun _ => False)
    (fun i P => screen d₀.device d₀.tune P i (d₀.stages i))
    (fun x i => Passed d₀.device d₀.tune (d₀.thresholdAt i) (d₀.reference x i))
    (fun x i => sweepCost d₀.device d₀.tune (d₀.thresholdAt i) (d₀.reference x i))
    (fun i => Sequence.run d₀.device d₀.tune i (d₀.thresholdAt i)
      (fun x => d₀.reference x i) (d₀.stages i))

abbrev Transcript := d₀.Early × d₀.Verdict × d₀.Late

def recorded (w : d₀.Draw) : d₀.Transcript :=
  (w.1,d₀.verdict w.1 w.2.1,w.2.2)

def execute : Eval (Spectrum ι M) d₀.Transcript :=
  fun P f => (d₀.prob P).avg fun w => f (d₀.recorded w) (d₀.total w.1 w.2.1 w.2.2)

theorem executed :
    Routine (Hardware ι M G d₀.device) (d₀.m+1) d₀.execute := by
  have he := (d₀.run_tests.parallel (Shared.fixed d₀.run_late)).attach d₀.run_low
  refine Eq.mp (congrArg (Routine (Hardware ι M G d₀.device) (d₀.m+1)) ?_) he
  funext P f
  simp only [execute,prob_avg,recorded,Fleet.both,total,add_assoc]

#print axioms run_tests
#print axioms executed

end Board
end Dark
end QuantumLearning.Stationary
