import LearnBridgeKernel
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Uniqueness of measures on the unit interval from all moments
-/

open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace QuantumLearning.Block.Learn

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {s x : ℝ} {a b n : ℕ}

open Polynomial

theorem onUnit_pow (hu : OnUnit μ) (n : ℕ) :
    Integrable (fun x => x^n) μ := by
  have h := kernel_int hu 0 n (show (0:ℝ) < 1/4 by norm_num)
  unfold kernel at h
  simpa using h

theorem onUnit_poly (hu : OnUnit μ) (p : ℝ[X]) : Integrable (fun x => p.eval x) μ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [eval_add]
    exact hp.add hq
  | monomial n c =>
    simp_rw [eval_monomial]
    exact (onUnit_pow hu n).const_mul c

theorem equal_poly (hu : OnUnit μ) (hv : OnUnit ν)
    (h : ∀ n : ℕ, (∫ x, x^n ∂μ) = ∫ x, x^n ∂ν) (p : ℝ[X]) :
    (∫ x, p.eval x ∂μ) = ∫ x, p.eval x ∂ν := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [eval_add]
    rw [integral_add (onUnit_poly hu p) (onUnit_poly hu q),
      integral_add (onUnit_poly hv p) (onUnit_poly hv q), hp, hq]
  | monomial n c =>
    simp_rw [eval_monomial]
    rw [integral_const_mul, integral_const_mul, h n]

theorem close_poly (hu : OnUnit μ) {p : ℝ[X]} {f : ℝ → ℝ} (hf : Integrable f μ)
    {ε : ℝ} (hp : ∀ x ∈ Set.Icc (0:ℝ) 1, |p.eval x - f x| < ε) :
    |(∫ x, p.eval x ∂μ) - ∫ x, f x ∂μ| ≤ ε * μ.real Set.univ := by
  rw [← integral_sub (onUnit_poly hu p) hf, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (hu.mono fun x hx => by
    rw [Real.norm_eq_abs]
    exact (hp x hx).le)

theorem onUnit_ext (hu : OnUnit μ) (hv : OnUnit ν)
    (h : ∀ n : ℕ, (∫ x, x^n ∂μ) = ∫ x, x^n ∂ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let d := |(∫ x, f x ∂μ) - ∫ x, f x ∂ν|
  suffices d = 0 from sub_eq_zero.mp (abs_eq_zero.mp this)
  by_contra hne
  have hd : 0 < d := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
  let ε := d / (μ.real Set.univ + ν.real Set.univ + 1)
  have hs : 0 < μ.real Set.univ + ν.real Set.univ + 1 := by positivity
  have he : 0 < ε := div_pos hd hs
  have hd' : ε * (μ.real Set.univ + ν.real Set.univ + 1) = d := div_mul_cancel₀ _ hs.ne'
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f f.continuous.continuousOn ε he
  have h₁ := close_poly hu (f.integrable (μ := μ)) hp
  have h₂ := close_poly hv (f.integrable (μ := ν)) hp
  rw [abs_sub_comm, equal_poly hu hv h] at h₁
  have h₃ : d ≤ ε * μ.real Set.univ + ε * ν.real Set.univ :=
    (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  linarith only [h₃, hd', he]

#print axioms equal_poly
#print axioms onUnit_ext

end QuantumLearning.Block.Learn
