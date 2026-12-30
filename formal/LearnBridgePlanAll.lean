import LearnBridgePlanAverage

/-!
# Global record with actual scheduling, summed risk and billed run count
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Plan
open Calibration ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {N L : ℕ}
open Fleet

namespace Book
variable (R : Book ι M G)

abbrev Scenario := ∀ i : Fin (R.J+1), R.Draw i.val

abbrev Record := ∀ i : Fin (R.J+1), R.Transcript i.val

def read (w : R.Scenario) : R.Record := fun i => R.recorded (w i)

def total (w : R.Scenario) := ∑ i : Fin (R.J+1), R.charge (w i)

variable [Nonempty ι]

def score (P : Spectrum ι M) (p : ℕ) (v : R.Record) :=
  ∑ i : Fin (R.J+1), R.residual P p (v i)

def law (P : Spectrum ι M) : Law R.Scenario :=
  independent (Y := fun i : Fin (R.J+1) => R.Draw i.val) (fun i => R.prob P i.val)

def algorithm : Eval (Spectrum ι M) R.Record :=
  fun P f => (R.law P).avg fun w => f (R.read w) (R.total w)

theorem routine :
    Routine (Hardware ι M G R.B) (R.N+1) R.algorithm :=
  (Shared.family (S := Hardware ι M G R.B) (r := R.N) (A := Unit)
    (U := fun i : Fin (R.J+1) => R.Draw i.val)
    (V := fun i : Fin (R.J+1) => R.Transcript i.val) (fun i => R.vacant i.val)
    (fun i P => R.prob P i.val) (fun _ _ w => R.recorded w) (fun _ _ w => R.charge w)
    (fun i => Shared.fixed (R.executed i.val))).run ()

theorem allocation (hp : Moment P R.s) (hd : Cover R.s R.δ R.J)
    (hj : Project.Strong R.s (2*j)) :
    (R.law P).avg (fun w => R.B.κ * (R.total w:ℝ)) ≤
      Billing.constant R.T ι R.s j * gross R.B R.s R.δ R.J R.N := by
  refine le_trans (le_of_eq ?_) (Billing.all_charges R.B R.T hp hd hj R.N)
  simp only [total,Nat.cast_sum,mul_sum]
  refine (independent_sum (Y := fun i : Fin (R.J+1) => R.Draw i.val)
    (fun i => R.prob P i.val) (fun _ w => R.B.κ * (R.charge w:ℝ))).trans ?_
  simp only [row_charge]
  rw [Fin.sum_univ_eq_sum_range (fun l => R.invoice P l)]
  simp only [invoice,sum_add_distrib]
  rfl

theorem risk (hp : Moment P R.s) (hd : Cover R.s R.δ R.J)
    (hj : Project.Strong R.s (2*j)) :
    (R.law P).avg (fun w => R.score P (2*j) (R.read w)) ≤
      Gate.fullCost R.T ι R.s j * R.δ^(2*j) := by
  refine le_trans (le_of_eq ?_) (Gate.combined R.B R.T hp hd R.N hj)
  refine (independent_sum (Y := fun i : Fin (R.J+1) => R.Draw i.val)
    (fun i => R.prob P i.val) (fun _ w => R.residual P (2*j) (R.recorded w))).trans ?_
  simp only [row_loss]
  exact Fin.sum_univ_eq_sum_range (fun l => ∑ a : Project.Index l,
    Gate.riskMode R.B R.T P R.s R.δ R.N R.J j a) _

#print axioms routine
#print axioms allocation
#print axioms risk

end Book

end Plan
end Dark
end QuantumLearning.Stationary
