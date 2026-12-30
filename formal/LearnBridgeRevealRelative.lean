import LearnBridgeDirectFinite

/-!
# Exact relative entropy price for revealing the live flag
-/

open Finset MeasureTheory Filter
open scoped ENNReal Topology Real NNReal
noncomputable section
namespace QuantumLearning.Stationary
open ProductTest
namespace BinaryDevice
open Info
open scoped Classical
variable {X : Type} [Fintype X] (B : BinaryDevice) (P Q : Law Bool)

open Calibration InformationTheory Direct

theorem marked_abs : record (B.marked P) ≪ record (B.marked Q) ↔ record P ≪ record Q := by
  rw [ac,ac]
  constructor
  · intro h y hy
    have hi := h (true,y)
    simp only [marked,↓reduceIte,mul_eq_zero,B.contrast.ne',false_or] at hi
    exact hi hy
  · rintro h ⟨a,y⟩
    cases a
    · exact id
    · simpa only [marked,↓reduceIte,mul_eq_zero,B.contrast.ne',false_or] using h y

theorem marked_ratio : divergence (B.marked P) (B.marked Q) = B.κ * divergence P Q := by
  rw [divergence,divergence,Law.avg,Fintype.sum_prod_type,Fintype.sum_bool,Law.avg,mul_sum]
  have hd (x : ℝ) : Real.log (x/x) = 0 := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [div_self hx,Real.log_one]
  simp only [ratio,marked,Bool.false_eq_true,↓reduceIte,hd,mul_zero,sum_const_zero,add_zero,
    mul_div_mul_left _ _ B.contrast.ne',mul_assoc]

theorem marked_kl : klDiv (record (B.marked P)) (record (B.marked Q)) =
    ENNReal.ofReal B.κ * klDiv (record P) (record Q) := by
  by_cases h : record P ≪ record Q
  · rw [finite_kl _ _ ((B.marked_abs P Q).mpr h),finite_kl _ _ h,
      marked_ratio,ENNReal.ofReal_mul B.contrast.le]
  · rw [klDiv_of_not_ac (mt (B.marked_abs P Q).mp h),klDiv_of_not_ac h,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr B.contrast).ne']

theorem erase_flag : (record (B.marked P)).map Prod.snd = record (B.noisy P) := by
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply measurable_snd (measurableSet_singleton y),
    record_apply _ (measurable_snd (measurableSet_singleton y)),point,hidden,Law.avg,
    Fintype.sum_prod_type,Fintype.sum_bool]
  simp [Set.indicator,add_comm]

theorem hidden_kl : klDiv (record (B.noisy P)) (record (B.noisy Q)) ≤
    ENNReal.ofReal B.κ * klDiv (record P) (record Q) := by
  rw [← erase_flag, ← erase_flag,← marked_kl]
  exact klDiv_map_le _ _ measurable_snd

#print axioms marked_kl
#print axioms hidden_kl

end BinaryDevice
end QuantumLearning.Stationary
