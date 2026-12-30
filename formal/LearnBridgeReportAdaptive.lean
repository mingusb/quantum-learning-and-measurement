import LearnBridgeReportConditional

/-!
# Moment bound for independent reporting under the pilot allocation
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Reporting
open Calibration ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}

def rawCost (T : Tuning M G) (ι : Type) [Fintype ι] (j : ℕ) :=
  Original.dimension ι ^ (2*j) * rawFactor T ι (2*j)

def pilotCost (T : Tuning M G) (ι : Type) [Fintype ι] (j : ℕ) :=
  rawCost T ι j * (liftFactor T ι ^ j +
    Real.exp 1 * (j.factorial * liftFactor T ι ^ j) + 1)

variable [Nonempty ι]

theorem rawCost_nn (T : Tuning M G) (j : ℕ) : 0 ≤ rawCost T ι j := by
  have := rawFactor_pos T ι (2*j)
  unfold rawCost Original.dimension
  positivity

theorem pilotCost_nn (T : Tuning M G) (j : ℕ) : 0 ≤ pilotCost T ι j := by
  have := rawCost_nn (ι := ι) T j
  have := liftFactor_pos T ι
  unfold pilotCost
  positivity

theorem pilot_loss (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (n : ℤ) (ht : 0 < t) (w : Outcomes (initialShots B t)) (j : ℕ) :
    (observe B T P n (responseShots B t w)).avg
      (fun y => Original.size (Original.read B T y - target P n)^(2*j)) ≤
        rawCost T ι j * ((liftFactor T ι ^ j + envelope (pilot B T P n) w *
          extraScale T ι (pilot B T P n) (initialShots B t) ^ j) * t^(2*j) + t^(2*j)) := by
  have hm := response_pos ht w
  exact (Original.original_moment B T P n j hm).trans
    (mul_le_mul_of_nonneg_left (add_le_add (conditional B T P n ht w j)
      (pow_le_pow_left₀ (by positivity) (response_inverse ht w) _)) (rawCost_nn _ _))

theorem adaptive (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (n : ℤ) (ht : 0 < t) (j : ℕ) :
    (twoBatch B T P n t).avg
      (fun r => Original.size (estimate T r - target P n)^(2*j)) ≤
        pilotCost T ι j * t^(2*j) := by
  rw [twoBatch,joint_avg]
  refine (Law.mono _ (fun w => pilot_loss B T P n ht w j)).trans ?_
  rw [Law.left,Law.add,Law.right,Law.add,Law.const,Law.const,Law.right]
  have hp := zero_lt_one.trans_le (extraScale_ge T ι (pilot B T P n) (initialShots B t))
  have h := (mul_le_mul_of_nonneg_right (envelope_mean (pilot B T P n) (initialShots B t))
    (pow_nonneg hp.le j)).trans (extraScale_decay T ι (pilot B T P n) j (initialShots B t))
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl h)
      (show 0 ≤ t^(2*j) by positivity)) (le_refl (t^(2*j)))) (rawCost_nn _ _)).trans_eq ?_
  unfold pilotCost
  ring

#print axioms adaptive

end Reporting
end Dark
end QuantumLearning.Stationary
