import WordDistanceTail

/-!
# A length estimate with a constant middle segment
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000


theorem Speed.total {f d : ℝ → ℝ} {B : ℝ} (h : Speed f d B) (hb : 0 ≤ B) :
    f 1 - f 0 ≤ 8/7 * B := by
  have hc := h.1.mono (Icc_subset_Icc (by norm_num : (0:ℝ) ≤ 1/14)
    (by norm_num : (13:ℝ)/14 ≤ 1))
  have ht (x : ℝ) (hx : x ∈ Ioo (1/14:ℝ) (13/14)) : x ∈ Ioo (0:ℝ) 1 := by
    constructor <;> linarith only [hx.1,hx.2]
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f d (by norm_num) hc
    (fun x hx => (h.2 x (ht x hx)).1)
  have hm := (h.2 _ (ht x hx)).2
  have hs : scale x = 1 := min_eq_left (le_min (by linarith only [hx.1])
    (by linarith only [hx.2]))
  rw [hs,one_mul] at hm
  have hd := le_of_sq_le_sq hm hb
  have hr := h.flip.start hb
  rw [sub_zero,show (1:ℝ)-1/14=13/14 by norm_num] at hr
  rw [eq_div_iff (by norm_num)] at he
  linarith only [hr,h.start hb,hd,he]

theorem smooth_square {p a e : ℝ} (hp : 0 ≤ p) (he : 0 < e) (hz : p = 0 → a = 0) :
    (a / (2 * Real.sqrt (p+e)))^2 ≤ (if 0 < p then a^2/p else 0) / 4 := by
  rcases hp.eq_or_lt with h | h
  · rw [hz h.symm, ← h]; norm_num
  rw [ite_eq_left h,div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  have hg := div_le_div_of_nonneg_left (sq_nonneg a) h (le_add_of_nonneg_right he.le)
  convert (div_le_div_of_nonneg_right hg (by norm_num : (0:ℝ) ≤ 4)) using 1
  rw [div_div,mul_comm (p+e)]
  norm_num

end QuantumLearning.WordDistance

#print axioms QuantumLearning.WordDistance.Speed.total
#print axioms QuantumLearning.WordDistance.smooth_square

