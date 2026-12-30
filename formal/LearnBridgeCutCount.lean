import LearnBridgeAdaptiveRepeats

/-!
# The inverse-square count bound in terms of true spectral power
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Samples
open Calibration ProductTest
variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0:ℝ) 1} {k m : ℕ}

variable {A c q : ℝ}

def cutoff (c : ℝ) := min 1 (c/4)

theorem cutoff_pos (hc : 0 < c) : 0 < cutoff c := lt_min zero_lt_one (by positivity)

theorem cutoff_le (c : ℝ) : cutoff c ≤ 1 := min_le_left _ _

theorem cutoff_lower (hq : 0 ≤ q) (hp : c*q ≤ p.val) :
    cutoff c * q ≤ p.val / 4 := by
  have h := mul_le_mul_of_nonneg_right (min_le_right 1 (c/4)) hq
  unfold cutoff
  linarith

theorem cutoff_scale (hc : 0 < c) (hA : 0 ≤ A) (hq : 0 ≤ q) (hp : c*q ≤ p.val) :
    1/(1+A*p.val/4)^2 ≤ 1/(cutoff c)^2 * (1/(1+A*q)^2) := by
  have hd := cutoff_pos hc
  have he : cutoff c * (1 + A*q) ≤ 1+A*p.val/4 := by
    linarith [cutoff_le c,mul_le_mul_of_nonneg_left (cutoff_lower hq hp) hA]
  rw [div_mul_div_comm,one_mul,← mul_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) he 2)

theorem cutoff_exp (hc : 0 < c) (hq : 0 ≤ q) (hp : c*q ≤ p.val) (k : ℕ) :
    Real.exp (-(k:ℝ)*p.val/4) ≤
      1/(cutoff c)^2 * Real.exp (-cutoff c*k*q) := by
  have hd := cutoff_pos hc
  refine le_trans (b := Real.exp (-cutoff c*k*q)) (Real.exp_le_exp.mpr ?_) ?_
  · linarith [mul_le_mul_of_nonneg_left (cutoff_lower hq hp) (Nat.cast_nonneg (α := ℝ) k)]
  apply le_mul_of_one_le_left (Real.exp_pos _).le
  exact (one_le_div (by positivity)).mpr (pow_le_one₀ hd.le (cutoff_le c))

theorem cutcount (hk : 0 < k) (hA : 0 ≤ A) (hc : 0 < c) (hq : 0 ≤ q)
    (hp : c*q ≤ p.val) :
    (iid (coin p) k).avg (fun w => 1/(repeats A w : ℝ)^2) ≤
      (1/(cutoff c)^2)/(k:ℝ)^2 * (1/(1+A*q)^2 + Real.exp (-cutoff c*k*q)) := by
  refine (inverse_mean hk hA p).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (cutoff_scale hc hA hq hp) (cutoff_exp hc hq hp k))
    (by positivity : (0:ℝ) ≤ 1/k^2)).trans_eq (by ring)

#print axioms cutoff_scale
#print axioms cutoff_exp
#print axioms cutcount

end Samples
end QuantumLearning.Stationary
