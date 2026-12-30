import LearnBridgeVolterra

/-!
# Factorial estimates for ordered integrals on an arbitrary cell
-/

open MeasureTheory Set
noncomputable section
namespace QuantumLearning.Control.Volterra

open Series

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {F G : ℝ → A} {l r t a : ℝ} {m n : ℕ}

theorem bound_antiderivative (a : ℝ) (hlr : l ≤ r) (n : ℕ) :
    (∫ s in Ico l r, a * bound (a*(s-l)) n) = bound (a*(r-l)) (n+1) := by
  have eqb (s : ℝ) : a * bound (a*(s-l)) n = (a^(n+1) / n.factorial) * (s-l)^n := by
    rw [bound, mul_pow, pow_succ]
    ring
  simp_rw [eqb]
  rw [integral_const_mul, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hlr, intervalIntegral.integral_comp_sub_right (fun s => s^n),
    integral_pow, sub_self, zero_pow (by omega : n+1 ≠ 0), sub_zero,
    bound, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow,
    div_eq_mul_inv (_^_ * _^_), mul_inv_rev]
  ring

theorem Generator.estimate (h : Generator F a) (ho : ‖(1:A)‖ ≤ 1)
    (hlr : l ≤ r) (n : ℕ) : ‖iter F l n r‖ ≤ bound (a*(r-l)) n := by
  induction n generalizing r with
  | zero => simpa [iter,bound] using ho
  | succ n ih =>
    rw [iter, ← bound_antiderivative a hlr]
    have hc : Continuous (fun s => a * bound (a*(s-l)) n) := by unfold bound; fun_prop
    refine norm_integral_le_of_norm_le (hc.integrableOn_Icc.mono_set Ico_subset_Icc_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    exact (norm_mul_le _ _).trans (mul_le_mul (h.limited s) (ih hs.1)
      (norm_nonneg _) h.nonneg)

theorem Generator.controlled (h : Generator F a) (ho : ‖(1:A)‖ ≤ 1)
    (hlr : l ≤ r) : Controlled (terms F l r) (a*(r-l)) := h.estimate ho hlr

#print axioms bound_antiderivative
#print axioms Generator.controlled

end QuantumLearning.Control.Volterra
