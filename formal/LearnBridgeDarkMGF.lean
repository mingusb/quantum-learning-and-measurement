import LearnBridgeDetectorNoise
import LearnBridgePilotCount

/-!
# Exponential bound for an absolute deviation in a finite Bernoulli experiment
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples
open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0:ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

theorem digit_mgf (p : Set.Icc (0:ℝ) 1) (x : ℝ) :
    (coin p).avg (fun y => Real.exp (x * digit y)) ≤ Real.exp (p.val * (Real.exp x - 1)) := by
  simp [Law.avg,coin,digit]
  linarith [Real.add_one_le_exp (p.val * (Real.exp x - 1))]

theorem count_mgf (p : Set.Icc (0:ℝ) 1) (x : ℝ) (k : ℕ) :
    (iid (coin p) k).avg (fun w => Real.exp (x * count w)) ≤
      Real.exp (k * p.val * (Real.exp x - 1)) := by
  have he (w : Outcomes k) : Real.exp (x * count w) = ∏ i, Real.exp (x * digit (w i)) := by
    rw [count,total,mul_sum,Real.exp_sum]
  simp_rw [he]
  refine le_trans (independent_mul (Y := fun _ : Fin k => Bool) (fun _ => coin p)
    (fun _ y => Real.exp (x * digit y))).le ?_
  rw [prod_const,card_univ,Fintype.card_fin]
  refine (pow_le_pow_left₀ ((coin p).nonneg (fun y => (Real.exp_pos (x * digit y)).le))
    (digit_mgf p x) k).trans_eq ?_
  rw [← Real.exp_natCast_mul,mul_assoc]

theorem exp_remainder (x : ℝ) :
    Real.exp x - 1 - x ≤ |x| * (Real.exp |x| - 1) := by
  have he : Real.exp x - 1 - x ≤ x * (Real.exp x - 1) := by
    have H := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at H
    linarith
  rcases le_total 0 x with hx | hx
  · simpa [abs_of_nonneg hx] using he
  rw [abs_of_nonpos hx]
  refine he.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left
    (add_le_add (Real.add_one_le_exp x) (Real.add_one_le_exp (-x))) (neg_nonneg.mpr hx)]

theorem centered_mgf (p : Set.Icc (0:ℝ) 1) (x : ℝ) (k : ℕ) :
    (iid (coin p) k).avg (fun w => Real.exp (x * (count w - k*p.val))) ≤
      Real.exp (k * p.val * (|x| * (Real.exp |x| - 1))) := by
  simp_rw [mul_sub x,sub_eq_add_neg,Real.exp_add,Law.right]
  refine (mul_le_mul_of_nonneg_right (count_mgf p x k) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (exp_remainder x)
    (mul_nonneg (Nat.cast_nonneg k) p.property.1)]

theorem absolute_mgf (p : Set.Icc (0:ℝ) 1) (hx : 0 ≤ x) (k : ℕ) :
    (iid (coin p) k).avg (fun w => Real.exp (x * |count w - k*p.val|)) ≤
      2 * Real.exp (k * p.val * (x * (Real.exp x - 1))) := by
  refine le_trans (Law.mono _ (g := fun w =>
    Real.exp (x * (count w - k*p.val)) + Real.exp (-x * (count w - k*p.val))) ?_) ?_
  · intro w
    rcases le_total 0 (count w - k*p.val) with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [abs_of_nonpos h,mul_neg,← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  rw [Law.add,two_mul]
  simpa [abs_neg,abs_of_nonneg hx] using
    add_le_add (centered_mgf p x k) (centered_mgf p (-x) k)

#print axioms centered_mgf
#print axioms absolute_mgf

end Dark
end QuantumLearning.Stationary
