import StopBridgeLogRatio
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

theorem ratio_rooted (x : X) (y : Y) : Rooted (ratios a₀ b₀ x y) :=
  relative_rooted (P.analytic x y) (P.agree x y)

theorem support (x : X) :
    ∀ᵐ t ∂angles, ∀ y, 0 < squareLaw a₀ y → 0 < altLaw b₀ x (circle t) y := by
  refine ae_all_iff.mpr fun y => ?_
  filter_upwards [(P.ratio_rooted x y).nonzero_ae] with t ht
  intro ha
  have hu : a₀ y ≠ 0 := by
    intro hh
    simp [squareLaw,hh] at ha
  have hh : b₀ x y (circle t) ≠ 0 := by
    intro he
    simp [ratios,relative,hu,he] at ht
  exact pow_pos (norm_pos_iff.mpr hh) _

theorem entropy_family (x : X) : Family (shares a₀) (ratios a₀ b₀ x) := by
  refine ⟨fun _ => mul_nonneg (by norm_num) (sq_nonneg _),P.ratio_rooted x,?_⟩
  filter_upwards [P.support x] with t ht
  rw [charge_eq]
  exact divergence_nonneg (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) P.normalize
    (P.sphere x _ (circle_norm t)) ht

theorem entropy_eq (x : X) :
    (fun t => divergence (squareLaw a₀) (altLaw b₀ x (circle t))) =ᵐ[angles]
      (fun t => ENNReal.ofReal (charge (shares a₀) (ratios a₀ b₀ x) t)) := by
  filter_upwards [P.support x] with t ht
  rw [charge_eq]
  exact divergence_eq (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) P.normalize
    (P.sphere x _ (circle_norm t)) ht

theorem entropy_bound (x : X) :
    weighted (fun t => divergence (squareLaw a₀) (altLaw b₀ x (circle t))) ≤
      ENNReal.ofReal (budget (shares a₀) (ratios a₀ b₀ x)) :=
  (weighted_mono (P.entropy_eq x).le).trans (P.entropy_family x).inequality

#print axioms support
#print axioms entropy_family
#print axioms entropy_bound
end PolynomialRecord
end Phase.Certification.Integrated
