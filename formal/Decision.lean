import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# A bounded decision rule for repeated binary experiments

The list stores the expectation of each complex measurement factor for
one hypothesis. For the second hypothesis take complex conjugates.
The two lists may have distinct real parts but share the same total
imaginary sum. This proof works with pairs of real numbers throughout.
-/

namespace QuantumLearning.Decision

structure Factor where
  a : ℝ
  x : ℝ
  ha : 0 ≤ a
  hu : a ≤ 1
  hx : 0 ≤ x
  hd : a^2 + x^2 ≤ 1

/-- The actual measurement statistic has modulus at most one. -/
theorem valid_statistic (t : ℝ) (h : t^2 ≤ 1) :
    (1 - (18/25)*t^2)^2 + ((24/25)*t)^2 ≤ 1 := by
  linarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h)]

def product : List Factor → ℝ × ℝ
  | [] => (1,0)
  | v::l => (v.a * (product l).1 - v.x * (product l).2,
              v.a * (product l).2 + v.x * (product l).1)

def total : List Factor → ℝ
  | [] => 0
  | v::l => v.x + total l
def deficit : List Factor → ℝ
  | [] => 0
  | v::l => (1 - v.a) + deficit l

theorem total_nonneg (l : List Factor) : 0 ≤ total l := by
  induction l with
  | nil => exact le_rfl
  | cons v l ih => exact add_nonneg v.hx ih
theorem deficit_nonneg (l : List Factor) : 0 ≤ deficit l := by
  induction l with
  | nil => exact le_rfl
  | cons v l ih => exact add_nonneg (sub_nonneg.mpr v.hu) ih

theorem product_norm (l : List Factor) :
    (product l).1^2 + (product l).2^2 ≤ 1 := by
  induction l with
  | nil => norm_num [product]
  | cons v l ih =>
    simp only [product]
    have h := mul_le_mul v.hd ih (add_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_one
    linarith only [h]

theorem imag_le (l : List Factor) : (product l).2 ≤ total l := by
  induction l with
  | nil => exact le_rfl
  | cons v l ih =>
    simp only [product,total]
    have hu : (product l).1 ≤ 1 := by
      nlinarith [product_norm l, sq_nonneg ((product l).1-1),sq_nonneg (product l).2]
    linarith only [mul_le_mul_of_nonneg_left ih v.ha,
      mul_le_mul_of_nonneg_right v.hu (total_nonneg l),
      mul_le_mul_of_nonneg_left hu v.hx]

theorem real_ge (l : List Factor) :
    1 - deficit l - (total l)^2 / 2 ≤ (product l).1 := by
  induction l with
  | nil => norm_num [product,deficit,total]
  | cons v l ih =>
    simp only [product,total,deficit]
    have h : 0 ≤ deficit l + (total l)^2 / 2 := by
      exact add_nonneg (deficit_nonneg l) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left ih v.ha,
      mul_le_mul_of_nonneg_left (imag_le l) v.hx, sq_nonneg v.x,
      mul_le_mul_of_nonneg_right v.hu h]

theorem imag_ge (l : List Factor) :
    total l * (1 - deficit l) - (total l)^3 / 6 ≤ (product l).2 := by
  induction l with
  | nil => norm_num [product,total,deficit]
  | cons v l ih =>
    simp only [product,total,deficit]
    have hx := v.hx
    have h := total_nonneg l
    have h1 : 0 ≤ v.x * (1-v.a) := mul_nonneg hx (sub_nonneg.mpr v.hu)
    have h2 : 0 ≤ v.x^3 + 3*v.x^2*total l := by positivity
    linarith only [ih,mul_le_mul_of_nonneg_left (imag_le l) (sub_nonneg.mpr v.hu),
      mul_le_mul_of_nonneg_left (real_ge l) hx,h1,h2]

/-- If k is the clipped witness value, the prescribed acceptance
probabilities differ by at least 3k/8. -/
theorem lower (p q : List Factor) (k : ℝ) (hn : 0 ≤ k) (hu : k ≤ 1)
    (hp : total p = (12/25)*k) (hq : total q = (12/25)*k)
    (hd : deficit p + deficit q ≤ 9/25) :
    3*k/8 ≤ ((product p).2 + (product q).2) / 2 := by
  have h1 := imag_ge p
  have h2 := imag_ge q
  rw [hp] at h1
  rw [hq] at h2
  have h3 : k^3 ≤ k := by
    linarith only [mul_nonneg (mul_nonneg hn (sub_nonneg.mpr hu))
      (add_nonneg zero_le_one hn)]
  linarith only [h1,h2,h3, hn, mul_le_mul_of_nonneg_left hd hn]

/-- The first part of the midpoint bound in the adaptive argument. -/
theorem transfer (x q b w : ℝ) (hh : q^2 ≤ x + 4*w*q/3)
    (hb : 2*b-b^2 = 4*w/3) : b^2*(q-1) ≤ x := by
  linarith only [hh, congrArg (fun z : ℝ => z*q) hb, sq_nonneg (q-b)]

end QuantumLearning.Decision

#print axioms QuantumLearning.Decision.valid_statistic
#print axioms QuantumLearning.Decision.lower
#print axioms QuantumLearning.Decision.transfer
