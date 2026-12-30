import PaperAuditJensen

/-!
# The exact cost of averaging the first measurement
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest.Averaging

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

variable {Z : Type*} [Fintype Z] (R : Law Z)
  {U K : Z → ℝ} {m : ℕ} {D r c : ℝ}

theorem powered (hm : 2 ≤ m) (hD : 0 ≤ D) (hr : 0 < r)
    (hu : ∀ z, 0 ≤ U z) (hmean : R.avg U ≤ r)
    (hlo : r^2/(2*Real.exp 1) ≤ R.avg K)
    (h : ∀ z, K z ^ m ≤ D^2 * U z^(m-1)) :
    r^(m+1) ≤ (2*Real.exp 1)^m * D^2 := by
  have hp := hlo.trans (average R hm hD hu hmean h)
  have hh := pow_le_pow_left₀ (by positivity) hp m
  rw [div_pow, power_back (by omega) hD hr.le, div_le_iff₀ (by positivity)] at hh
  apply le_of_mul_le_mul_right _ (show 0 < r^(m-1) by positivity)
  rw [← pow_add, show m+1+(m-1)=2*m by omega, pow_mul]
  exact hh.trans_eq (by ring)

theorem to_constant (hD : 0 ≤ D) (hr : 0 < r)
    (hc : 0 < c) (hp : r^(m+1) ≤ (2*Real.exp 1)^m * (D/c)^2) :
    c * (2 * Real.exp 1) ^ (-(m : ℝ)/2) * r ^ (((m+1 : ℕ) : ℝ)/2) ≤ D := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hD
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_mul_natCast hr.le,Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),Real.rpow_neg (by positivity),
    Real.rpow_natCast,Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq ?_
  field_simp

end QuantumLearning.ProductTest.Averaging

#print axioms QuantumLearning.ProductTest.Averaging.powered
#print axioms QuantumLearning.ProductTest.Averaging.to_constant
