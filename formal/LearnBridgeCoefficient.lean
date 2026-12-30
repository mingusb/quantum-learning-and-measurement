import LearnBridgeDisk
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Cauchy extraction with the degree raised to the requested order
-/

open Finset Metric
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control

variable {a b z : ℂ} {k n : ℕ} {B : ℝ} {p : ℕ → ℂ}

theorem seriesPoly_deriv (p : ℕ → ℂ) (hn : n ≤ k) :
    iteratedDeriv n (seriesPoly p k) 0 = p n * n.factorial := by
  unfold seriesPoly
  rw [iteratedDeriv_fun_sum (f := fun j z => p j * z ^ j) (by intros; fun_prop)]
  rw [sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_of_le hn))]
  · rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, ite_eq_left rfl]
  · intro i _ hi
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, ite_eq_right (Ne.symm hi),
      Nat.cast_zero, mul_zero]

theorem coefficient_bound (hk : 0 < k) (hn : n ≤ k)
    (h : ∀ x : ℝ, |x| ≤ 1 → ‖seriesPoly p k x‖ ≤ B) :
    ‖p n‖ ≤ B * Real.exp 1 * (k : ℝ)^n := by
  have hd : Differentiable ℂ (seriesPoly p k) := by unfold seriesPoly; fun_prop
  have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (c := 0) n (by positivity : 0 < 1 / (k : ℝ)) hd.diffContOnCl
    (C := B * Real.exp 1) (fun _ hz => disk_bound h (by simpa using le_of_eq (mem_sphere.mp hz)))
  rw [seriesPoly_deriv p hn, norm_mul, Complex.norm_natCast, one_div, inv_pow,
    div_inv_eq_mul] at hh
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (Nat.factorial_pos n) :
    0 < (n.factorial : ℝ))
  exact hh.trans_eq (by ring)

#print axioms seriesPoly_deriv
#print axioms coefficient_bound

end QuantumLearning.Control
