import LearnBridgeFourthSum

/-!
# Probability and overlap bounds in terms of the same two-sided power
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
variable {G : ℝ}

namespace Tuning
variable (T : Tuning M G) (P Q : Spectrum ι M) (n : ℤ) (a b : Channel ι) {d : ℝ}
open Calibration ProductTest Samples
variable {k m : ℕ}

def band := T.amp^2 * P.both n

theorem band_nonneg : 0 ≤ T.band P n :=
  mul_nonneg (sq_nonneg _) (P.both_nonneg _)

theorem band_le : T.band P n ≤ 1 := by
  rw [band]
  refine (mul_le_mul_of_nonneg_left (P.both_bound n) (sq_nonneg _)).trans ?_
  have hp := T.positive
  have h := pow_le_pow_left₀ (by positivity) T.small 2
  rw [mul_pow,Real.sq_sqrt P.nonneg] at h
  linarith

theorem shift_sq {g : ι → ℝ} (h : g a.1 = T.amp) :
    ‖(modulation n a).shift P g‖^2 ≤ T.band P n / 2 := by
  rw [T.shift_norm P n a h,mul_pow,band,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (P.component_le n a) (sq_nonneg _)

theorem parity_rare : ‖T.parity P n a b true‖ ≤ T.band P n := by
  exact ((modulation n a).odd_bound (modulation n b) P _
    (T.shift_small P n a (T.left a b)) (T.shift_small P n b (T.right a b))).trans
      ((add_le_add (T.shift_sq P n a (T.left a b))
        (T.shift_sq P n b (T.right a b))).trans_eq (add_halves _))

theorem probability_rare (q : Spoke) :
    T.chances P n (a,b,true,q) ≤ T.band P n := by
  let A := T.pair a b
  let u := modulation n a
  let v := modulation n b
  change (A.four u v (phaseAt q) true).probability P ≤ _
  refine (le_add_of_nonneg_right
    ((A.four u v (phaseAt q).opposite true).nonneg_probability P)).trans ?_
  rw [A.odd_sum]
  have hu := (u.mass_high P A.strength).trans (T.shift_sq P n a (T.left a b))
  have hv := (v.mass_high P A.strength).trans (T.shift_sq P n b (T.right a b))
  linarith [T.band_nonneg P n]

theorem fourth_scale (m : ℕ) :
    fourth (T.band P n) m ≤ (1+T.amp^2)^2 * fourth (P.both n) m := by
  have hq := P.both_nonneg n
  let c := 1 + T.amp^2
  have hc : 1 ≤ c := le_add_of_nonneg_right (sq_nonneg _)
  have h : T.band P n ≤ c * P.both n :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hq
  refine (fourth_mono (T.band_nonneg P n) h (Nat.cast_nonneg m)).trans ?_
  change fourth (c * _) _ ≤ c^2 * fourth _ _
  unfold fourth
  rw [mul_pow,mul_add,← mul_div_assoc,← mul_div_assoc]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by nlinarith : c ≤ c^2) hq) (by positivity))

theorem even_suppressed (m : ℕ) :
    ‖T.parity P n a b true‖^4 * fourth 1 m ≤ fourth (T.band P n) m := by
  have hp := T.band_nonneg P n
  have hq := T.band_le P n
  have h₂ : ‖T.parity P n a b true‖^4 ≤ T.band P n ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (T.parity_rare P n a b) _).trans
      (pow_le_pow_of_le_one hp hq (by decide))
  unfold fourth
  rw [mul_add,← mul_div_assoc,← mul_div_assoc,one_pow,mul_one]
  exact add_le_add (div_le_div_of_nonneg_right h₂ (by positivity))
    (div_le_div_of_nonneg_right (h₂.trans (by nlinarith)) (by positivity))

#print axioms probability_rare
#print axioms fourth_scale
#print axioms even_suppressed

end Tuning
end Readout
end Wick
end QuantumLearning.Stationary
