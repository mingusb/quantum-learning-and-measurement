import LearnBridgeBillVariance

/-!
# Summed cost of the original per-frequency preparation envelopes
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Billing
open Calibration ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {N L : ℕ}

theorem one_band (B : BinaryDevice) (hp : Moment P s) (hd : Cover s δ J)
    (N ℓ : ℕ) :
    ∑ a : Project.Index ℓ, tariff B P s (Project.quota s δ J ℓ) δ N ℓ a.val ≤
      2 * Gate.interim B s δ J N ℓ +
        (2+32*M) * (1/δ^2 * decay s ℓ) + 2 * (size ℓ * extra s δ N ℓ) := by
  have hm := P.nonneg
  unfold tariff
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_div,
    sum_const,card_univ,nsmul_eq_mul]
  refine add_le_add (add_le_add (bulk B hd N ℓ) ?_) ?_
  · refine (div_le_div_of_nonneg_right (mass hp hd.positive ℓ) (sq_nonneg _)).trans ?_
    rw [div_eq_mul_one_div (2+_),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (small_share hd ℓ) (by positivity)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Gate.count_le _) (extra_nonneg _ _ _ _)

def frameCost (M s : ℝ) :=
  2 * (Gate.interimCost s * geom (1/4)) +
    (2+32*M) * geom (Bands.order s / 4) + 2 * premium s

theorem frameCost_nn (hm : 0 ≤ M) (hs : 0 < s) : 0 ≤ frameCost M s := by
  have := Gate.interimCost_nn hs
  have := geom_pos (by norm_num : (0:ℝ) < 1/4)
  have := geom_pos (div_pos (order_pos hs) (by norm_num : (0:ℝ) < 4))
  have := premium_pos s
  unfold frameCost
  positivity

theorem total (B : BinaryDevice) (hp : Moment P s) (hd : Cover s δ J) (N : ℕ) :
    ∑ ℓ ∈ range (J+1), ∑ a : Project.Index ℓ,
      tariff B P s (Project.quota s δ J ℓ) δ N ℓ a.val ≤
        frameCost M s * gross B s δ J N := by
  have hm := P.nonneg
  have hδ := hd.accuracy
  have hv := scanVolume_pos B hδ J N
  have ha := Gate.interimCost_nn hd.positive
  have hg := geom_pos (by norm_num : (0:ℝ) < 1/4)
  have hh := geom_pos (div_pos (order_pos hd.positive) (by norm_num : (0:ℝ) < 4))
  have h1 : scanVolume B δ J N ≤ gross B s δ J N :=
    (le_add_of_nonneg_right (by positivity)).trans (gross_ge _ _ _ _ _)
  refine (sum_le_sum fun ℓ _ => one_band B hp hd N ℓ).trans ?_
  simp only [sum_add_distrib,← mul_sum]
  rw [frameCost,add_mul _ _ (gross _ _ _ _ _),add_mul _ _ (gross _ _ _ _ _),mul_assoc 2 (Gate.interimCost _ * _),mul_assoc (2+32*M),mul_assoc 2 (premium _),
    mul_comm (premium _)]
  refine add_le_add (add_le_add ?_ ?_) (mul_le_mul_of_nonneg_left
    (extra_price B N hd) zero_le_two)
  · exact mul_le_mul_of_nonneg_left ((Gate.bill B hd N).trans
      (mul_le_mul_of_nonneg_left h1 (by positivity))) zero_le_two
  rw [mul_comm (geom _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (gross_floor B s hδ J N)
      (geom_sum _ (div_pos (order_pos hd.positive) (by norm_num : (0:ℝ) < 4)))
      (sum_nonneg fun _ _ => (decay_pos s _).le) (gross_pos B s hδ J N).le) (by positivity)

#print axioms total

end Billing
end Dark
end QuantumLearning.Stationary
