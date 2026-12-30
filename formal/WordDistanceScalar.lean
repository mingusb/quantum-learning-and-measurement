import WordDistanceProduct

/-!
# Local information along a probability segment
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000


open Receiver.Decision

def scale (t : ℝ) := min 1 (min (14*t) (14*(1-t)))

theorem scale_le {t : ℝ} (hi : t ∈ Ioo (0:ℝ) 1) : scale t ≤ 28*t*(1-t) := by
  have hb := min_le_right (1:ℝ) (min (14*t) (14*(1-t)))
  rcases le_total t (1/2) with ht | ht
  · refine (hb.trans (min_le_left _ _)).trans ?_
    nlinarith [hi.1]
  · refine (hb.trans (min_le_right _ _)).trans ?_
    nlinarith [hi.2]

theorem local_bound {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    scale t * ((q - p)^2 / ((1-t)*p + t*q)) ≤
      28 * (Real.sqrt q - Real.sqrt p)^2 := by
  have ho : 0 ≤ (1-t)*p + t*q :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) hp) (mul_nonneg ht.1.le hq)
  rcases ho.eq_or_lt with he | he
  · rw [← he,div_zero,mul_zero]; positivity
  rw [← mul_div_assoc,div_le_iff₀ he]
  refine (mul_le_mul_of_nonneg_right (scale_le ht) (sq_nonneg _)).trans ?_
  have hb : t*(1-t)*(Real.sqrt q + Real.sqrt p)^2 ≤ (1-t)*p+t*q := by
    have hr : (1-t)*p+t*q - t*(1-t)*(Real.sqrt q + Real.sqrt p)^2 =
        (t*Real.sqrt q - (1-t)*Real.sqrt p)^2 := by
      rw [add_sq,sub_sq,mul_pow,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt hq]
      ring
    exact sub_nonneg.mp (hr.ge.trans' (sq_nonneg _))
  have ha : q - p = (Real.sqrt q - Real.sqrt p)*(Real.sqrt q + Real.sqrt p) := by
    rw [mul_comm,← sq_sub_sq,Real.sq_sqrt hp,Real.sq_sqrt hq]
  rw [ha,mul_pow]
  calc
    _ = 28*(Real.sqrt q-Real.sqrt p)^2 *
      (t*(1-t)*(Real.sqrt q+Real.sqrt p)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

end QuantumLearning.WordDistance

#print axioms QuantumLearning.WordDistance.scale_le
#print axioms QuantumLearning.WordDistance.local_bound

