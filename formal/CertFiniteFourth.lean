import CertFiniteEnergy

/-!
# A fourth moment computed by contraction against one coordinate pair
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D] [DecidableEq D]

theorem cross_moment (i j k l : D) :
    ∑ x : Draw D, cross x i j * cross x k l = (count D : ℂ) *
     ((1:Mat D) i j * (1:Mat D) k l + (1:Mat D) i l * (1:Mat D) k j -
       (1:Mat D) i j * (1:Mat D) i l * (1:Mat D) k j) :=
    four_moment i j k l

theorem cross_diagonal (f : D → ℂ) (i : D) :
    ∑ x : Draw D, cross x i i * ((‖rowSum f x‖^2 : ℝ):ℂ) = count D * (energy f:ℂ) := by
  simp only [cross,phase_unit,one_mul,← Complex.ofReal_sum,row_average,Complex.ofReal_mul]

theorem cross_off (f : D → ℂ) {i j : D} (h : i ≠ j) :
    ∑ x : Draw D, cross x i j * ((‖rowSum f x‖^2:ℝ):ℂ) =
      (count D : ℂ) * (f j * conj (f i)) := by
  simp only [row_expand,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  have he (k : D) : ∑ x : Draw D, ∑ l, cross x i j * cross x k l * f k * conj (f l) =
      (count D : ℂ) * (1:Mat D) k j * f k * conj (f i) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,cross_moment,Matrix.one_apply_ne h,zero_mul,zero_add,
      sub_zero]
    simp [Matrix.one_apply,ite_mul,mul_ite]
  simp only [he]
  simp [Matrix.one_apply,mul_ite,ite_mul]

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.cross_moment
#print axioms Phase.Certification.Finite.cross_diagonal
#print axioms Phase.Certification.Finite.cross_off

