import StopBridgeFilling
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

def halfLength (n : ℕ) := (n.sqrt + 1) / 2

lemma halfLength_pos (hn : 0 < n) : 0 < halfLength n := by
  have hh := Nat.sqrt_pos.mpr hn
  unfold halfLength
  omega

lemma root_floor (n : ℕ) : (n.sqrt:ℝ) ≤ √(n:ℝ) :=
  Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)

lemma root_ceil (n : ℕ) : √(n:ℝ) ≤ (n.sqrt:ℝ) + 1 := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by exact_mod_cast (Nat.lt_succ_sqrt' n).le⟩

lemma halfLength_le (n : ℕ) : (halfLength n:ℝ) ≤ √(n:ℝ) := by
  refine le_trans ?_ (root_floor n)
  apply Nat.cast_le.mpr
  unfold halfLength
  omega

lemma halfLength_size (n : ℕ) : √(n:ℝ) ≤ 2 * (halfLength n:ℝ) + 1 := by
  refine (root_ceil n).trans (add_le_add ?_ le_rfl)
  have hh : n.sqrt ≤ 2 * halfLength n := by unfold halfLength; omega
  exact_mod_cast hh

lemma shifted_zero_lower (L : ℕ) : Real.log (2*(L:ℝ)+1) / 2 ≤ shifted L 0 := by
  simpa only [add_zero,div_one] using log_lower L (le_refl (0:ℝ))

lemma shifted_log (hn : 0 < n) (hl : √(n:ℝ) ≤ 2 * (L:ℝ) + 1) :
    Real.log n / 4 ≤ shifted L 0 := by
  have hh := Real.log_le_log (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn)) hl
  rw [Real.log_sqrt (Nat.cast_nonneg _)] at hh
  linarith [shifted_zero_lower L]

lemma halfLength_log (hm : 2 ≤ m) :
    Real.log m / 4 - 1/2 ≤ shifted (halfLength (m/2)) 0 := by
  have hn : 0 < m/2 := by omega
  have hh : (m:ℝ) ≤ 3 * ((m/2:ℕ):ℝ) := by exact_mod_cast (by omega : m ≤ 3*(m/2))
  have he := Real.log_le_log (show (0:ℝ) < m by exact_mod_cast (by omega : 0 < m)) hh
  rw [Real.log_mul (by norm_num) (Nat.cast_pos.mpr hn).ne'] at he
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num),
    shifted_log hn (halfLength_size _)]

lemma ratio_lower_aux {N H W J : ℝ} (hn : 0 < N) (hw : 0 < W) (hj : 0 ≤ J)
    (he : W ≤ N * H + 3*N) (hs : √N * H - 2*√N ≤ √J) :
    H - 7 ≤ J / W := by
  rw [le_div_iff₀ hw]
  rcases le_total H 7 with hh|hh
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) hw.le).trans hj
  have h1 := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hh)
  have h2 := pow_le_pow_left₀
    (show 0 ≤ √N * (H - 2) by exact mul_nonneg (Real.sqrt_nonneg _) (by linarith))
    (show √N * (H - 2) ≤ √J by linarith) 2
  rw [mul_pow,Real.sq_sqrt hn.le,Real.sq_sqrt hj] at h2
  linarith

#print axioms halfLength_log
#print axioms ratio_lower_aux
end QuantumLearning.StopBridge.Prices
