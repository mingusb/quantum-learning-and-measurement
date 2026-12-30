import LearnBridgeSurveyMeans

/-!
# Uniform expected loss and cost of the adaptive survey over the moment class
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

omit [Nonempty ι] in
theorem pilot_sum :
    ((dyadic σ δ J).prepaid : ℝ) ≤
      4 * ∑ j ∈ range (J+1), size j * (countAt σ δ J j : ℝ) := by
  rw [prepaid,Nat.cast_sum,sum_coe_sort _ (fun n => ((dyadic σ δ J).pilots n : ℝ))]
  simp only [dyadic,frame_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  refine le_trans (b := ∑ _ ∈ shell j, (countAt σ δ J j : ℝ))
    (le_of_eq (sum_congr rfl fun i hi => by rw [shell_level hi])) ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (shell_card _) (Nat.cast_nonneg _)

theorem survey_cost (hd : Design σ δ J) (hC : 0 ≤ C)
    (h : Grouped P σ C) :
    ((dyadic σ δ J).survey T P).avg (fun w => ((dyadic σ δ J).amount w : ℝ)) ≤
      T.overhead ι C * (size J / δ * costSeries) := by
  rw [dyadic_cost]
  refine (sum_le_sum fun j _ =>
    T.group_mean_cost P h (count_pos hd.accuracy σ J j) j).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hd.pilot_cost (T.overhead_pos ι hC).le

theorem survey_loss (hd : Design σ δ J) (hC : 0 ≤ C)
    (h : Grouped P σ C) :
    ((dyadic σ δ J).survey T P).avg ((dyadic σ δ J).loss T P) ≤
      T.varianceFactor ι * C * (δ^4 * lossSeries σ) := by
  rw [dyadic_loss]
  refine (sum_le_sum fun j _ => T.group_mean_loss P h hd.accuracy J j).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hd.sum4 (mul_nonneg (T.varianceFactor_nonneg _) hC)

def costConstant (ι : Type) [Fintype ι] := 2 * T.overhead ι (32*M) * costSeries

def errorConstant (ι : Type) [Fintype ι] (s : ℝ) :=
  T.varianceFactor ι * (32*M) * lossSeries (order s)

omit [Nonempty ι] in
theorem costConstant_pos (ι : Type) [Fintype ι] (hM : 0 ≤ M) :
    0 < costConstant T ι :=
  mul_pos (mul_pos zero_lt_two (T.overhead_pos ι (by positivity))) costSeries_pos

theorem errorConstant_nonneg (ι : Type) [Fintype ι] [Nonempty ι] (s : ℝ) (hM : 0 ≤ M) :
    0 ≤ errorConstant T ι s :=
  mul_nonneg (mul_nonneg (T.varianceFactor_nonneg _) (by positivity))
    (lossSeries_pos (order_le _)).le

theorem means (hs : 0 < s) (hd : Design (order s) δ J) (h : Moment P s) :
    let V := dyadic (order s) δ J
    (V.survey T P).avg (fun w => (V.amount w : ℝ)) ≤ costConstant T ι * price s δ ∧
    (V.survey T P).avg (V.loss T P) ≤ errorConstant T ι s * δ^4 := by
  have hC : 0 ≤ 32*M := mul_nonneg (by norm_num) P.nonneg
  refine ⟨(survey_cost T P hd hC (h.group hs)).trans ?_,
    (survey_loss T P hd hC (h.group hs)).trans_eq (by unfold errorConstant; ring)⟩
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hd.total_price costSeries_pos.le)
    (T.overhead_pos ι hC).le).trans_eq (by unfold costConstant; ring)

#print axioms pilot_sum
#print axioms survey_cost
#print axioms survey_loss
#print axioms means

end Plan
end Readout
end Wick
end QuantumLearning.Stationary
