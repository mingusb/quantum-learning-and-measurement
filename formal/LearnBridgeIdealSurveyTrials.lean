import LearnBridgeGaussianRate
import LearnBridgeMeshPerformance
import LearnBridgeIdealSettings

/-!
# Every pilot and parity bit in the noiseless survey is a physical setting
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

namespace Plan
variable (U : Plan)
variable {β ε : ℝ} {N : ℕ}
open Operational (clean)
open Fleet

theorem seen_clean (a : Set.Icc (0:ℝ) 1) : Dark.seen clean a = a := by
  apply Subtype.ext
  simp [Dark.seen,clean]

theorem pilot_test (n : ℤ) :
    Dark.Hardware ι M G clean Bool (fun P => coin (T.rate P n)) := by
  have he := Dark.allowed_pilot ι clean T n
  simp only [Dark.pilot,seen_clean] at he
  exact he

omit [Nonempty ι] in
theorem parity_test (n : ℤ) (z : Station ι) :
    Dark.Hardware ι M G clean Bool (fun P => coin (T.event P n z)) := by
  have he := Dark.allowed_read clean T n (false,z)
  simp only [seen_clean] at he
  exact he

theorem initial_run :
    Routine (Dark.Hardware ι M G clean) 1
      (fun P f => (U.firstLaw T P).avg fun w => f w U.prepaid) :=
  Routine.stocks (U := U.Prelude) (fun _ _ => false) (fun n P => U.initial T P n)
    (fun n => U.pilots n) (fun n => Dark.repeated (pilot_test T n.val) (U.pilots n))

omit [Nonempty ι] in
theorem repeat_run (n : ℤ) (k : ℕ) :
    Routine (Dark.Hardware ι M G clean) 1
      (fun P f => (T.batch P n k).avg fun w => f w (Fintype.card (Station ι) * k)) := by
  have he := Routine.stocks (U := fun _ : Station ι => Outcomes k) (fun _ _ => false)
    (fun z P => iid (coin (T.event P n z)) k) (fun _ => k)
    (fun z => Dark.repeated (parity_test T n z) k)
  simp only [sum_const,card_univ,smul_eq_mul] at he
  exact he

def charge (ι : Type) [Fintype ι] (w : U.First) :=
  ∑ n : U.frame, Fintype.card (Station ι) * repeats (U.multiplier n) (w n)

omit [Nonempty ι] in
theorem subsequent (w : U.First) :
    Routine (Dark.Hardware ι M G clean) 1
      (fun P f => (U.secondLaw T P w).avg fun y => f y (U.charge ι w)) :=
  Routine.stocks (U := fun n : U.frame => U.Stage ι n (w n)) (fun _ _ _ => false)
    (fun n P => U.additional T P n (w n))
    (fun n => Fintype.card (Station ι) * repeats (U.multiplier n) (w n))
    (fun n => repeat_run T n.val _)

#print axioms initial_run
#print axioms subsequent

end Plan
end Readout
end Wick
end QuantumLearning.Stationary
