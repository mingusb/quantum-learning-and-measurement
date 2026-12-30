import StopBridgeArcInner
import StopBridgeEntropy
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

theorem integrated (B : X → ℝ → ℝ)
    (hb : ∀ x t, ‖innerValue a₀ b₀ x (circle t)‖ ≤ B x t) :
    ∑ x, information (B x) ≤ ENNReal.ofReal (h * calls a₀ N) := by
  refine (sum_le_sum fun x _ => (P.inner_schur x).inequality (hb x)).trans_eq ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => (P.inner_schur x).derivative_nonneg),
    P.inner_total]

theorem sensitivity :
    ∑ x, information (fun t => affinity (squareLaw a₀) (altLaw b₀ x (circle t))) ≤
      ENNReal.ofReal (h * calls a₀ N) :=
  P.integrated _ (fun _ _ => affinity_inner _ _ _ _)

theorem fixed_sensitivity (n : ℕ) (he : ∀ y, N y = n) :
    ∑ x, information (fun t => affinity (squareLaw a₀) (altLaw b₀ x (circle t))) ≤
      ENNReal.ofReal ((h:ℝ) * n) := by
  rw [← P.fixed n he]
  exact P.sensitivity

omit P in
theorem coarse {a : Y × I → ℂ} {b : X → Y × I → ℂ → ℂ} {M : Y × I → ℕ}
    (H : PolynomialRecord a b M h) :
    ∑ x, information (fun t => affinity (fun y => ∑ i, squareLaw a (y,i))
      (fun y => ∑ i, altLaw b x (circle t) (y,i))) ≤ ENNReal.ofReal (h * calls a M) :=
  H.integrated _ (fun _ _ => (affinity_inner _ _ _ _).trans
    (grouped _ _ (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)))

#print axioms integrated
#print axioms fixed_sensitivity
#print axioms coarse
end PolynomialRecord
end Phase.Certification.Integrated
