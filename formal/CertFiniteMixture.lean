import CertFinitePoints

/-!
# Combining coordinate vectors and flat phase vectors
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D] [DecidableEq D]

omit [Fintype D] in
theorem diagonal_correction (i j k l : D) :
    (1:Mat D) j i * ((1:Mat D) k i * (1:Mat D) l i) =
      (1:Mat D) i j * (1:Mat D) i l * (1:Mat D) k j := by
  by_cases h : i = j
  · subst j
    rw [Matrix.one_apply_eq,one_mul,one_mul,mul_comm]
    simp [Matrix.one_apply,eq_comm]
  · rw [Matrix.one_apply_ne h,Matrix.one_apply_ne (Ne.symm h)]
    ring

theorem basis_four (i j k l : D) : (∑ a : D, project (basis a) i j * project (basis a) k l) =
      (1:Mat D) i j * (1:Mat D) i l * (1:Mat D) k j := by
  simp only [basis_project]
  rw [Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq,one_mul,diagonal_correction]
  · intro j _ hj
    rw [Matrix.one_apply_ne (Ne.symm hj),zero_mul,zero_mul]
  · simp

theorem flat_four (i j k l : D) :
    (∑ x : Draw D, project (flat x) i j * project (flat x) k l) =
      (count D : ℂ) * ((1 : Mat D) i j * (1 : Mat D) k l +
        (1 : Mat D) i l * (1 : Mat D) k j - (1 : Mat D) i j * (1 : Mat D) i l * (1 : Mat D) k j)
        / ((dim D : ℂ)*(dim D : ℂ)) := by
  simp only [flat_project,div_mul_div_comm,← Finset.sum_div,four_moment]

theorem combine {d n x y : ℂ} (hd : d ≠ 0) (hd' : d+1 ≠ 0) (hn : n ≠ 0) :
    (d*(d+1))⁻¹ * y + d / ((d+1)*n) * (n*(x-y)/(d*d)) = x/(d*(d+1)) := by
  field_simp
  ring

theorem mixture [Nonempty D] (i j k l : D) :
    (∑ x : D ⊕ Draw D, (prob x : ℂ) *
      (project (direction x) i j * project (direction x) k l)) =
      ((1 : Mat D) i j * (1 : Mat D) k l + (1 : Mat D) i l * (1 : Mat D) k j) / den D := by
  rw [Fintype.sum_sum_type]
  simp only [prob,direction,Sum.elim_inl,Sum.elim_inr,← Finset.mul_sum,
    basis_four,flat_four,den,Complex.ofReal_inv,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_one]
  apply combine
  · exact Complex.ofReal_ne_zero.mpr dim_pos.ne'
  · rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (add_pos dim_pos zero_lt_one).ne'
  · exact Complex.ofReal_ne_zero.mpr count_pos.ne'

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.diagonal_correction
#print axioms Phase.Certification.Finite.basis_four
#print axioms Phase.Certification.Finite.flat_four
#print axioms Phase.Certification.Finite.combine
#print axioms Phase.Certification.Finite.mixture

