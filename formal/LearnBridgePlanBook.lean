import LearnBridgePlanSweep

/-!
# Complete latent record and observable record for a single band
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

structure Book (ι : Type) (M G : ℝ) where
  B : BinaryDevice
  T : Tuning M G
  s : ℝ
  δ : ℝ
  N : ℕ
  J : ℕ

namespace Book

variable (R : Book ι M G)

def tolerance (ℓ : ℕ) := Project.quota R.s R.δ R.J ℓ

def tests (ℓ : ℕ) := Gate.inspection R.B R.s R.δ R.N R.J ℓ

def D (ℓ : ℕ) := Gate.reportingRule R.B R.s R.δ R.N R.J ℓ

abbrev Early (ℓ : ℕ) := Project.BatchData R.B ι R.s (R.tolerance ℓ) ℓ

abbrev Tests (ℓ : ℕ) := Project.Index ℓ → Sheet ι (R.tests ℓ)

abbrev Late (ℓ : ℕ) := Project.Index ℓ → (R.D ℓ).Record ι

abbrev Draw (ℓ : ℕ) := R.Early ℓ × R.Tests ℓ × R.Late ℓ

abbrev Transcript (ℓ : ℕ) := R.Early ℓ × (Project.Index ℓ → Prop) × R.Late ℓ

def vacant (ℓ : ℕ) : R.Transcript ℓ :=
  (fun _ _ _ => false,fun _ => False,fun _ => (R.D ℓ).dummy ι)

def early (P : Spectrum ι M) (ℓ : ℕ) := Project.observeBatch R.B R.T P R.s (R.tolerance ℓ) ℓ

def testing (P : Spectrum ι M) (ℓ : ℕ) : Law (R.Tests ℓ) :=
  independent (Y := fun _ : Project.Index ℓ => Sheet ι (R.tests ℓ))
    (fun i => screen R.B R.T P i.val (R.tests ℓ))

variable [Nonempty ι]

def late (P : Spectrum ι M) (ℓ : ℕ) : Law (R.Late ℓ) :=
  independent (Y := fun _ : Project.Index ℓ => (R.D ℓ).Record ι)
    (fun i => (R.D ℓ).law R.B R.T P i.val)

def prob (P : Spectrum ι M) (ℓ : ℕ) : Law (R.Draw ℓ) where
  p w := (R.early P ℓ).p w.1 * ((R.testing P ℓ).p w.2.1 * (R.late P ℓ).p w.2.2)
  pos w := mul_nonneg ((R.early P ℓ).pos _) (mul_nonneg ((R.testing P ℓ).pos _)
    ((R.late P ℓ).pos _))
  total := by
    simp only [Fintype.sum_prod_type,← mul_sum,Law.total,mul_one]

theorem prob_avg (P : Spectrum ι M) (ℓ : ℕ) (f : R.Draw ℓ → ℝ) :
    (R.prob P ℓ).avg f = (R.early P ℓ).avg fun x => (R.testing P ℓ).avg fun y =>
      (R.late P ℓ).avg fun z => f (x,y,z) := by
  simp only [prob,Law.avg,Fintype.sum_prod_type,mul_sum,mul_assoc]

theorem last_avg (P : Spectrum ι M) (a : Project.Index ℓ)
    (f : Sheet ι (R.tests ℓ) → (R.D ℓ).Record ι → ℝ) :
    ((R.testing P ℓ).avg fun y => (R.late P ℓ).avg fun z => f (y a) (z a)) =
    (screen R.B R.T P a.val (R.tests ℓ)).avg fun y =>
      ((R.D ℓ).law R.B R.T P a.val).avg (f y) := by
  have h (y : R.Tests ℓ) : ((R.late P ℓ).avg fun z => f (y a) (z a)) =
      ((R.D ℓ).law R.B R.T P a.val).avg (f (y a)) :=
    independent_one (Y := fun _ : Project.Index ℓ => (R.D ℓ).Record ι)
      (fun i => (R.D ℓ).law R.B R.T P i.val) a _
  refine ((R.testing P ℓ).avg_congr h).trans ?_
  exact independent_one (Y := fun _ : Project.Index ℓ => Sheet ι (R.tests ℓ))
    (fun i => screen R.B R.T P i.val (R.tests ℓ)) a
    (fun w => ((R.D ℓ).law R.B R.T P a.val).avg (f w))

#print axioms prob_avg
#print axioms last_avg

end Book

end Plan
end Dark
end QuantumLearning.Stationary
