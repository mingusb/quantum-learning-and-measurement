import CertFiniteBound

/-!
# The fourth moment of the random phase linear form
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
theorem multiply_row (f : D → ℂ) (x : Draw D) :
    (‖rowSum f x‖^2)^2 = ∑ i, ∑ j,
      (cross x i j * ((‖rowSum f x‖^2:ℝ):ℂ) * (f i * conj (f j))).re := by
  let t := ‖rowSum f x‖^2
  change t^2 = _
  have he : ((t^2:ℝ):ℂ) = ∑ i, ∑ j, cross x i j * (t:ℂ) * (f i * conj (f j)) := by
    rw [sq,Complex.ofReal_mul]
    calc
      _ = (∑ i, ∑ j, cross x i j * (f i * conj (f j))) * (t : ℂ) :=
        congrArg (· * (t : ℂ)) (row_expand f x)
      _ = _ := by
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _
  rw [← Complex.ofReal_re (t^2),he,Complex.re_sum]
  simp only [Complex.re_sum,t]

theorem row_sq (f : D → ℂ) :
    ∑ x : Draw D, (‖rowSum f x‖^2)^2 ≤ count D * 2 * energy f ^ 2 := by
  simp only [multiply_row]
  rw [Finset.sum_comm,← cross_sum_total]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Complex.re_sum,← Finset.sum_mul]
  exact cross_sum_le f i j

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.multiply_row
#print axioms Phase.Certification.Finite.row_sq

