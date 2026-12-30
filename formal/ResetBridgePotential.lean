import ResetBridgeLower
import ResetBridgeLog

/-!
# Two telescoping costs for variable gate angles

The first potential changes rule at the small squared-angle threshold.
The second charges only a late portion of the block. It allows the
cost of a single block to remain small even when the tree cost is finite.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

namespace Envelope
open ResetInventory

variable {u T a b r W : ℝ}


def extra (T a : ℝ) : ℝ :=
  if a^2 ≤ T then 0 else 1 + (Real.log (a^2)-Real.log T)/4

def base (u a : ℝ) : ℝ := min 1 (a^2/u) + extra u a

def total (u T r a : ℝ) := base u a + r*extra T a

def price (u T r a b : ℝ) :=
  u + if b^2 ≤ T then b^2-a^2 else (b^2-a^2)/r

def coefficient (W u r : ℝ) :=
  2 + Real.log (W/u)/4 + if r = 1 then 0 else r*(1+Real.log r/4)

lemma extra_nonneg (ht : 0 < T) (a : ℝ) : 0 ≤ extra T a := by
  unfold extra
  split
  case isTrue => exact le_rfl
  case isFalse he =>
    have h := Real.log_le_log ht (le_of_not_ge he)
    linarith only [h]

lemma log_increment (ha : 0 < a) (hb : a ≤ b) :
    (b-a)/(b+a) ≤ (Real.log (b^2)-Real.log (a^2))/4 := by
  rw [Real.log_pow,Real.log_pow]
  norm_num
  linarith only [(log_step ha hb).1]

lemma extra_step (ht : 0 < T) (ha : 0 ≤ a) (hb : a ≤ b) (h : T < b^2) :
    (b-a)/(b+a) ≤ extra T b - extra T a := by
  rw [extra,ite_eq_right h.not_ge,extra]
  split
  case isTrue he =>
    have hp : 0 < b := by nlinarith
    have hh : (b-a)/(b+a) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith only [hh,Real.log_le_log ht h.le]
  case isFalse he =>
    have hp : 0 < a := by nlinarith
    linarith only [log_increment hp hb]

lemma extra_mono (ht : 0 < T) (ha : 0 ≤ a) (hb : a ≤ b) : extra T a ≤ extra T b := by
  rcases le_or_gt (b^2) T with h|h
  · rw [extra,ite_eq_left ((pow_le_pow_left₀ ha hb 2).trans h),extra,ite_eq_left h]
  exact sub_nonneg.mp ((div_nonneg (sub_nonneg.mpr hb) (add_nonneg (ha.trans hb) ha)).trans
    (extra_step ht ha hb h))

lemma base_mono (hu : 0 < u) (ha : 0 ≤ a) (hb : a ≤ b) : base u a ≤ base u b :=
  add_le_add (min_le_min le_rfl
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hb _) hu.le)) (extra_mono hu ha hb)

lemma price_pos (hu : 0 < u) (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : a ≤ b) :
    0 < price u T r a b := by
  have h := sub_nonneg.mpr (pow_le_pow_left₀ ha hb 2)
  unfold price
  refine add_pos_of_pos_of_nonneg hu ?_
  split
  · exact h
  · exact div_nonneg h (by linarith)

lemma base_step (hu : 0 < u) (ha : 0 ≤ a) (hb : a ≤ b) :
    (b-a)^2/(u+(b^2-a^2)) ≤ base u b - base u a := by
  have hd := sub_nonneg.mpr (pow_le_pow_left₀ ha hb 2)
  rcases le_or_gt (b^2) u with h|h
  · have h' := (pow_le_pow_left₀ ha hb 2).trans h
    rw [base,base,extra,ite_eq_left h,extra,ite_eq_left h',
      min_eq_right ((div_le_one hu).mpr h),min_eq_right ((div_le_one hu).mpr h'),
      add_zero,add_zero,← sub_div]
    exact div_le_div₀ hd (by nlinarith) hu (le_add_of_nonneg_right hd)
  have h₁ : (b-a)^2/(u+(b^2-a^2)) ≤ (b-a)/(b+a) := by
    have hp : 0 < b := by nlinarith
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_nonneg (sub_nonneg.mpr hb) hu.le]
  refine (h₁.trans (extra_step hu ha hb h)).trans ?_
  have ht := min_le_min (le_refl (1:ℝ))
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hb 2) hu.le)
  unfold base
  linarith only [ht]

theorem step (hu : 0 < u) (ht : 0 < T) (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : a ≤ b) :
    (b-a)^2 / price u T r a b ≤ total u T r b - total u T r a := by
  have hr' : 0 < r := by linarith
  have hd := sub_nonneg.mpr (pow_le_pow_left₀ ha hb 2)
  unfold price total
  split
  case isTrue h =>
    linarith only [base_step hu ha hb,mul_le_mul_of_nonneg_left (extra_mono ht ha hb) hr'.le]
  case isFalse h =>
    have hp : 0 < b := by nlinarith
    have hx : (b-a)^2 / (u+(b^2-a^2)/r) ≤ r*((b-a)/(b+a)) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [mul_add (r*(b-a)),mul_comm r (b-a),mul_assoc (b-a) r ((b^2-a^2)/r),mul_div_cancel₀ _ hr'.ne']
      linarith only [mul_nonneg (mul_nonneg hr'.le (sub_nonneg.mpr hb)) hu.le]
    linarith only [hx,base_mono hu ha hb,mul_le_mul_of_nonneg_left
      (extra_step ht ha hb (lt_of_not_ge h)) hr'.le]

lemma total_zero (hu : 0 < u) (ht : 0 < T) (r : ℝ) : total u T r 0 = 0 := by
  simp [total,base,extra,hu.le,ht.le]

end Envelope
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Envelope.step
