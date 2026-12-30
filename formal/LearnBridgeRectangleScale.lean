import LearnBridgeOperatorProduct

/-!
# Normalized local test error and the physical rectangle volume
-/

open Finset Metric
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control

variable {a b z : ℂ} {k n : ℕ} {B : ℝ} {p : ℕ → ℂ}
open ProductTest
variable {a h δ : ℝ}

def localConstant (n : ℕ) := 12 * Real.exp 1 * (2 * Real.exp 1)^((n : ℝ)/2)

theorem localConstant_pos (n : ℕ) : 0 < localConstant n := by
  unfold localConstant
  positivity

theorem root_cancel (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    (x^n)^(1/(n : ℝ)) = x := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [← Real.rpow_natCast_mul hx, mul_one_div_cancel hn', Real.rpow_one]

theorem rectangle_scale (ha : 0 < a) (hh : 0 < h) (hδ : 0 ≤ δ) (hn : 1 ≤ n) :
    h^n * (2 * (a^n*2 * rate n ((3 * δ * Real.exp 1 * (k : ℝ)^n / h^n) / (a^n*2)))) ≤
      localConstant n * a^(n-1) * k * δ^(1/(n : ℝ)) * h^(n-1) := by
  let x := (k : ℝ) / (h*a)
  have hx : 0 ≤ x := by unfold x; positivity
  have hc : (3 * δ * Real.exp 1 * (k : ℝ)^n / h^n) / (a^n*2) ≤
      3 * Real.exp 1 * δ * x^n := by
    unfold x
    rw [div_pow, mul_pow]
    field_simp
    linarith only [show 0 ≤ δ * (k : ℝ)^n by positivity]
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have he : (3 * Real.exp 1)^(1/(n : ℝ)) ≤ 3 * Real.exp 1 := by
    exact (Real.rpow_le_rpow_of_exponent_le
      (by linarith only [Real.one_le_exp zero_le_one] : 1 ≤ 3 * Real.exp 1)
      (one_div_le_one_div_of_le zero_lt_one hn')).trans_eq
      (by rw [div_one, Real.rpow_one])

  have hb := Real.rpow_le_rpow (by positivity) hc (by positivity : 0 ≤ 1/(n : ℝ))
  rw [Real.mul_rpow (by positivity) (by positivity), root_cancel hn hx,
    Real.mul_rpow (by positivity) hδ] at hb
  unfold rate
  calc
    _ ≤ h^n * (2 * (a^n*2 * ((2 * Real.exp 1)^((n : ℝ)/2) *
        ((3 * Real.exp 1)^(1/(n : ℝ)) * δ^(1/(n : ℝ)) * x)))) := by gcongr
    _ ≤ h^n * (2 * (a^n*2 * ((2 * Real.exp 1)^((n : ℝ)/2) *
        (3 * Real.exp 1 * δ^(1/(n : ℝ)) * x)))) := by gcongr
    _ = _ := by
      unfold x localConstant
      have hn₁ : a^n = a^(n-1) * a := by rw [← pow_succ, Nat.sub_add_cancel hn]
      have hn₂ : h^n = h^(n-1) * h := by rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [hn₁, hn₂]
      field_simp
      ring

#print axioms rectangle_scale

end QuantumLearning.Control
