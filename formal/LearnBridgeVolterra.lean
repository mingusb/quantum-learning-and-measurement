import LearnBridgeBitGap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Volterra iteration of a bounded strongly measurable generator
-/

open MeasureTheory Set
noncomputable section
namespace QuantumLearning.Control.Volterra

open Series

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {F G : ℝ → A} {l r t a : ℝ} {m n : ℕ}

structure Generator (F : ℝ → A) (a : ℝ) : Prop where
  measurable : StronglyMeasurable F
  limited : ∀ t, ‖F t‖ ≤ a

def iter (F : ℝ → A) (l : ℝ) : ℕ → ℝ → A
  | 0, _ => 1
  | n+1, t => ∫ s in Ico l t, F s * iter F l n s

def terms (F : ℝ → A) (l r : ℝ) (n : ℕ) := iter F l n r

omit [NormedAlgebra ℝ A] in
theorem Generator.nonneg (h : Generator F a) : 0 ≤ a :=
  (norm_nonneg _).trans (h.limited 0)

omit [NormedAlgebra ℝ A] in
theorem Generator.times (h : Generator F a) {X : ℝ → A} (hx : Continuous X) (l r : ℝ) :
    IntervalIntegrable (fun t => F t * X t) volume l r := by
  refine ((continuous_const.mul hx.norm : Continuous fun t => a * ‖X t‖).intervalIntegrable l r).mono_fun'
    (h.measurable.mul hx.stronglyMeasurable).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun t =>
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h.limited t) (norm_nonneg _))

theorem continuous_primitive {g : ℝ → A} (hg : ∀ x y, IntervalIntegrable g volume x y) (l : ℝ) :
    Continuous (fun t => ∫ s in Ico l t, g s) := by
  have h := (intervalIntegral.continuous_primitive hg l).comp (continuous_const.max continuous_id : Continuous fun t => max l t)
  apply h.congr
  intro t
  change (∫ s in l..max l t, g s) = _
  rcases le_total l t with hl | hl
  · rw [max_eq_right hl, intervalIntegral.integral_of_le hl, integral_Ico_eq_integral_Ioc]
  rw [max_eq_left hl, intervalIntegral.integral_same, Ico_eq_empty_of_le hl, setIntegral_empty]

theorem Generator.iter_continuous (h : Generator F a) (l : ℝ) (n : ℕ) :
    Continuous (iter F l n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact continuous_primitive (h.times ih) l

theorem Generator.integrable (h : Generator F a) (l r : ℝ) (n : ℕ) :
    IntegrableOn (fun s => F s * iter F l n s) (Ico l r) := by
  rcases le_total l r with hl | hl
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hl).mp
      (h.times (h.iter_continuous l n) l r)).mono_set Ico_subset_Icc_self
  rw [Ico_eq_empty_of_le hl]
  exact integrableOn_empty

#print axioms Generator.iter_continuous
#print axioms Generator.integrable

end QuantumLearning.Control.Volterra
