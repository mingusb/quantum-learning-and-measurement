import StopBridgeArcEntropy
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

namespace PolynomialRecord
variable (P : PolynomialRecord a₀ b₀ N h)
include P

theorem ratio_derivative (y : Y) (hy : a₀ y ≠ 0) :
    ∑ x, deriv (ratios a₀ b₀ x y) 1 = (h:ℂ) * N y := by
  simp only [ratios,fun x => relative_deriv (P.analytic x y) hy]
  rw [← Finset.sum_div,P.derivative,mul_div_cancel_right₀ _ hy]

theorem ratio_cost (y : Y) :
    ∑ x, shares a₀ y * (deriv (ratios a₀ b₀ x y) 1).re =
      2 * h * (squareLaw a₀ y * N y) := by
  by_cases hy : a₀ y = 0
  · simp [hy,squareLaw,shares]
  rw [← Finset.mul_sum,← Complex.re_sum,P.ratio_derivative y hy,shares]
  simp
  ring

theorem entropy_total :
    ∑ x, budget (shares a₀) (ratios a₀ b₀ x) = 2 * h * calls a₀ N := by
  unfold budget
  rw [sum_comm]
  simp only [P.ratio_cost,calls,Finset.mul_sum]

theorem actual :
    ∑ x, weighted (fun t => divergence (squareLaw a₀) (altLaw b₀ x (circle t))) ≤
      ENNReal.ofReal (2 * h * calls a₀ N) := by
  refine (sum_le_sum fun x _ => P.entropy_bound x).trans_eq ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => (P.entropy_family x).budget_nonnegative),
    P.entropy_total]

theorem actual_fixed (n : ℕ) (he : ∀ y, N y = n) :
    ∑ x, weighted (fun t => divergence (squareLaw a₀) (altLaw b₀ x (circle t))) ≤
      ENNReal.ofReal (2 * (h:ℝ) * n) := by
  rw [← P.fixed n he]
  exact P.actual

#print axioms ratio_derivative
#print axioms entropy_total
#print axioms actual
#print axioms actual_fixed
end PolynomialRecord
end Phase.Certification.Integrated
