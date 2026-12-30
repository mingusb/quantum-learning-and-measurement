import StopBridgeDiameter
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

namespace Local
variable {s : ℝ}

open InnerProductSpace

open Complex (I)

def arc (t : ℝ) := π-2*arctan (cos t)
def rim (t : ℝ) := 8 * circle t

theorem circle_relation (t : ℝ) : 1 + circle t ^ 2 = 2 * (cos t:ℂ) * circle t := by
  have hh := congrArg (fun z => z * circle t) (Complex.add_conj (circle t))
  rw [add_mul,Complex.conj_mul',circle_norm,Complex.ofReal_one,one_pow,circle_re,
    Complex.ofReal_mul,Complex.ofReal_ofNat,add_comm,← pow_two] at hh
  exact hh

theorem circle_diff (t : ℝ) :
    1 - circle t ^ 2 = -2*I*(sin t:ℂ)*circle t := by
  have h : I*(sin t:ℂ) = circle t - (cos t:ℂ) := by rw [circle_trig];ring
  linear_combination circle_relation t + 2 * circle t * h

theorem arc_divisor (t : ℝ) :
    divisor (circle t) = (-2*I*circle t) * (1 + I*(cos t:ℂ)) := by
  rw [divisor,circle_relation]
  linear_combination 2 * circle t * (cos t:ℂ) * Complex.I_sq

theorem arc_ne (t : ℝ) : -2*I*circle t ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (circle_not_zero _)

theorem arc_inverse (t : ℝ) : inverse (circle t) = circle (arc t) := by
  rw [inverse,arc_divisor,arc,cayley_arc,
    show (1+circle t ^ 2+2*I*circle t) =
      (-2*I*circle t) * -(1 - I*(cos t:ℂ)) by
      rw [circle_relation]
      linear_combination 2 * circle t * (cos t:ℂ) * Complex.I_sq,
    mul_div_mul_left _ _ (arc_ne _)]

theorem arc_candidate (t : ℝ) :
    candidate (circle t) = ((2*sin t:ℝ):ℂ) / (1 + I*(cos t:ℂ)) := by
  rw [candidate,arc_divisor,circle_diff,← div_div]
  congr 1
  rw [div_eq_iff (arc_ne _)]
  push_cast
  ring

theorem arc_map (ht : t ∈ Set.Icc (0:ℝ) π) :
    halfMap (circle (arc t)) = rim t := by
  rw [← arc_inverse,rim]
  apply half_inverse
  · rw [arc_divisor]
    exact mul_ne_zero (arc_ne _) (one_add_i _)
  rw [arc_candidate]
  exact branch _ _ (mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2))

#print axioms arc_inverse
#print axioms arc_map
end Local
end Phase.Certification.Integrated
