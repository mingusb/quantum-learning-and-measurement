import StopBridgePrincipalRoot
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

namespace Local
variable {s : ℝ}

open InnerProductSpace

open Complex (I)

def divisor (v : ℂ) := 1 + v^2 - 2*I*v
def inverse (v : ℂ) := (1+v^2+2*I*v) / divisor v
def candidate (v : ℂ) := 2*(1-v^2) / divisor v

theorem candidate_square (hw : divisor w ≠ 0) : candidate w ^ 2 = radical (inverse w) := by
  rw [candidate,radical,inverse]
  field_simp
  unfold divisor
  linear_combination -8*w^2 * Complex.I_sq

theorem half_inverse (hw : divisor w ≠ 0)
    (hs : 0 < (candidate w).re ∨ candidate w = 0) : halfMap (inverse w) = 8*w := by
  rw [halfMap,div_eq_iff (denominator_ne _),denominator,root_unique (candidate_square hw) hs,
    inverse,candidate]
  field_simp
  unfold divisor
  linear_combination -4*w * Complex.I_sq

theorem ratio_re (a b : ℝ) :
    ((a:ℂ) / (1 + I*b)).re = a/(1+b^2) := by
  rw [Complex.div_re,Complex.normSq_apply]
  simp
  ring

theorem one_add_i (a : ℝ) : 1 + I*(a:ℂ) ≠ 0 := by
  intro hh
  have h := congrArg Complex.re hh
  simp at h

theorem one_sub_i (a : ℝ) : 1 - I*(a:ℂ) ≠ 0 := by
  simpa [sub_eq_add_neg] using one_add_i (-a)

theorem branch (a b : ℝ) (ha : 0 ≤ a) :
    0 < ((a:ℂ) / (1 + I*b)).re ∨ (a:ℂ) / (1 + I*b) = 0 := by
  rcases ha.eq_or_lt with he | he
  · exact Or.inr (by simp [← he])
  exact Or.inl (by rw [ratio_re];positivity)

#print axioms candidate_square
#print axioms half_inverse
#print axioms branch
end Local
end Phase.Certification.Integrated
