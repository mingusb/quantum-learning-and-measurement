import LearnBridgeSurveyPlan

/-!
# The whole survey has the per-frequency law after marginalization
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

theorem mean_cost :
    (U.survey T P).avg (fun w => (U.amount w : ℝ)) =
      ∑ n ∈ U.frame, (T.run P n (U.pilots n) (U.multiplier n)).avg
        (fun w => (Tuning.cost w : ℝ)) := by
  simp only [amount,due,Nat.cast_sum]
  refine Eq.trans ?_ (sum_coe_sort U.frame (fun n => (T.run P n (U.pilots n)
    (U.multiplier n)).avg (fun w => (Tuning.cost w : ℝ))))
  exact rounds_sum (U.initial T P) (U.additional T P)
    (fun _ w => (Tuning.cost w : ℝ))

theorem mean_loss :
    (U.survey T P).avg (U.loss T P) =
      ∑ n ∈ U.frame, (T.run P n (U.pilots n) (U.multiplier n)).avg (T.loss P n) := by
  refine Eq.trans ?_ (sum_coe_sort U.frame (fun n =>
    (T.run P n (U.pilots n) (U.multiplier n)).avg (T.loss P n)))
  exact rounds_sum (U.initial T P) (U.additional T P) (fun n => T.loss P n)

theorem dyadic_cost :
    ((dyadic σ δ J).survey T P).avg (fun w => ((dyadic σ δ J).amount w : ℝ)) =
      ∑ j ∈ range (J+1), ∑ n ∈ shell j,
        (T.run P n (countAt σ δ J j) (stretch σ j)).avg (fun w => (Tuning.cost w : ℝ)) := by
  rw [mean_cost]
  simp only [dyadic,frame_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun n hn => by rw [← shell_level hn]; rfl

theorem dyadic_loss :
    ((dyadic σ δ J).survey T P).avg ((dyadic σ δ J).loss T P) =
      ∑ j ∈ range (J+1), ∑ n ∈ shell j,
        (T.run P n (countAt σ δ J j) (stretch σ j)).avg (T.loss P n) := by
  rw [mean_loss]
  simp only [dyadic,frame_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun n hn => by rw [← shell_level hn]; rfl

#print axioms dyadic_cost
#print axioms dyadic_loss

end Plan
end Readout
end Wick
end QuantumLearning.Stationary
