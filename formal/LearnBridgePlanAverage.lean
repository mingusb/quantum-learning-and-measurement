import LearnBridgePlanBand

/-!
# Exact loss and invoice identities for a full band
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

variable [Nonempty ι]

def guess (v : R.Transcript ℓ) (a : Project.Index ℓ) :=
  if v.2.1 a then Reporting.quoted (R.D ℓ) R.B R.T (v.2.2 a) else R.ref v.1 a

def residual (P : Spectrum ι M) (p : ℕ) (v : R.Transcript ℓ) :=
  ∑ a : Project.Index ℓ, Gate.gap (R.guess v a) (target P a.val) ^ p

theorem row_loss (P : Spectrum ι M) (j ℓ : ℕ) :
    (R.prob P ℓ).avg (fun w => R.residual P (2*j) (R.recorded w)) =
      ∑ a : Project.Index ℓ, Gate.riskMode R.B R.T P R.s R.δ R.N R.J j a := by
  rw [prob_avg]
  simp only [residual,Law.sum_avg]
  refine sum_congr rfl fun a _ => ?_
  refine (R.early P ℓ).avg_congr fun x => ?_
  exact R.last_avg P a (fun y z =>
    Gate.gap (Gate.decide R.B R.T (Gate.scale ι M R.s) (R.tolerance ℓ) (R.ref x a) y
      (Reporting.quoted (R.D ℓ) R.B R.T z)) (target P a.val) ^ (2*j))

def invoice (P : Spectrum ι M) (ℓ : ℕ) :=
  (∑ a : Project.Index ℓ, Gate.meanWork R.B R.T P R.s (R.tolerance ℓ) a (R.tests ℓ)) +
  ∑ a, Billing.charges R.B R.T P R.s R.δ R.N R.J ℓ a

theorem row_charge (P : Spectrum ι M) (ℓ : ℕ) :
    (R.prob P ℓ).avg (fun w => R.B.κ * (R.charge w:ℝ)) = R.invoice P ℓ := by
  rw [prob_avg]
  simp only [charge,billEarly,billTests,billLate,Nat.cast_add,Nat.cast_sum,mul_add,mul_sum,
    Law.add,Law.sum_avg,Law.const,invoice,Billing.charges,sum_add_distrib]
  rw [add_left_comm]
  refine congrArg₂ (· + ·) (sum_congr rfl fun a _ => ?_)
    (congrArg₂ (· + ·) (sum_congr rfl fun _ _ => ?_) (sum_congr rfl fun a _ => ?_))
  · refine (R.early P ℓ).avg_congr fun x => ?_
    exact independent_one (Y := fun _ : Project.Index ℓ => Sheet ι (R.tests ℓ))
      (fun i => screen R.B R.T P i.val (R.tests ℓ)) a
      (fun y => R.B.κ * (Gate.work R.B R.T (Gate.scale ι M R.s)
        (R.tolerance ℓ) (R.ref x a) y:ℝ))
  · rw [Nat.cast_mul]
    rfl
  · refine (independent_one (Y := fun _ : Project.Index ℓ => (R.D ℓ).Record ι)
      (fun i => (R.D ℓ).law R.B R.T P i.val) a
      (fun z => R.B.κ * ((R.D ℓ).price z:ℝ))).trans ?_
    exact Law.avg_congr _ fun z => mul_comm _ _

#print axioms row_loss
#print axioms row_charge

end Book

end Plan
end Dark
end QuantumLearning.Stationary
