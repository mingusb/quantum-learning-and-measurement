import LearnBridgeJoukowski
import Mathlib.Analysis.Complex.AbsMax

/-!
# Extending a real-interval bound to a small complex disk
-/

open Finset Metric
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control

variable {a b z : ℂ} {k n : ℕ} {B : ℝ} {p : ℕ → ℂ}

def seriesPoly (p : ℕ → ℂ) (k : ℕ) (z : ℂ) :=
  ∑ j ∈ range (k+1), p j * z^j

def rescaled (p : ℕ → ℂ) (k : ℕ) (a : ℂ) :=
  ∑ j ∈ range (k+1), p j * ((a^2+1)/2)^j * a^(k-j)

theorem rescaled_id (p : ℕ → ℂ) (k : ℕ) (hab : a*b = 1) (hz : a+b = 2*z) :
    rescaled p k a = seriesPoly p k z * a^k := by
  have he : (a^2+1)/2 = z*a := by
    calc
      _ = (a+b)*a/2 := by rw [add_mul, mul_comm b a, hab]; ring
      _ = _ := by rw [hz]; ring
  rw [rescaled, seriesPoly, Finset.sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [he, mul_pow, ← mul_assoc, mul_assoc (p j * z^j), ← pow_add, Nat.add_sub_of_le hj']

theorem rescaled_bound
    (h : ∀ x : ℝ, |x| ≤ 1 → ‖seriesPoly p k x‖ ≤ B)
    (ha : ‖a‖ ≤ 1) : ‖rescaled p k a‖ ≤ B := by
  have hd : Differentiable ℂ (rescaled p k) := by unfold rescaled; fun_prop
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := ball (0 : ℂ) 1) isBounded_ball hd.diffContOnCl
  · intro z hz
    have hz' : ‖z‖ = 1 := by simpa using frontier_ball_subset_sphere hz
    obtain ⟨h₁,h₂⟩ := circle_sum hz'
    rw [rescaled_id p k h₁ h₂, norm_mul, norm_pow, hz', one_pow, mul_one]
    exact h z.re ((Complex.abs_re_le_norm _).trans_eq hz')
  · rw [closure_ball _ one_ne_zero]
    simpa using ha

theorem disk_bound
    (h : ∀ x : ℝ, |x| ≤ 1 → ‖seriesPoly p k x‖ ≤ B) (hz : ‖z‖ ≤ 1 / (k : ℝ)) :
    ‖seriesPoly p k z‖ ≤ B * Real.exp 1 := by
  obtain ⟨a, b, hab, hsum, ha⟩ := reciprocal_roots z
  have hb : ‖b‖^k ≤ Real.exp 1 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (reciprocal_bound hab hsum) k).trans ?_
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    by_cases hk : k = 0
    · simp [hk]
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (k : ℝ))).mp hz
  have he : seriesPoly p k z = rescaled p k a * b^k := by
    rw [rescaled_id p k hab hsum, mul_assoc, ← mul_pow, hab, one_pow, mul_one]
  rw [he, norm_mul, norm_pow]
  have hh := rescaled_bound h ha
  exact mul_le_mul hh hb (by positivity) ((norm_nonneg _).trans hh)

#print axioms disk_bound

end QuantumLearning.Control
