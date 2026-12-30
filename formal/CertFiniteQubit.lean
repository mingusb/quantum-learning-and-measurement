import CertFiniteScalar

/-!
# The two dimensional centered matrix identity
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open UnitaryMemory
open QuantumLearning.Block.Lower (traceNorm trace_dual traceNorm_nonneg)
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

theorem sum_two {α : Type} [AddCommMonoid α] (hd : Fintype.card D = 2)
    {i j : D} (h : i ≠ j) (f : D → α) : (∑ a, f a) = f i + f j := by
  have he : ({i,j} : Finset D) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hd,h]
  rw [← he,Finset.sum_insert (by simp [h]),Finset.sum_singleton]

theorem half_diagonal (hd : Fintype.card D = 2) {i j : D} (h : i ≠ j)
    (A : Mat D) : A.trace = A i i + A j j := sum_two hd h _

theorem anticommutator (hd : Fintype.card D = 2) (ht : A.trace = 0) :
    Aᴴ*A + A*Aᴴ = (Aᴴ*A).trace • 1 := by
  ext i j : 1
  by_cases h : i = j
  · subst j
    obtain ⟨k,hk⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < Fintype.card D by omega) i
    have ht' := (half_diagonal hd hk A).symm.trans ht
    have he : A k k = - A i i := eq_neg_of_add_eq_zero_left ht'
    rw [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,
      half_diagonal hd hk]
    simp only [Matrix.mul_apply,sum_two hd hk,Matrix.conjTranspose_apply,he,star_neg]
    ring
  · have he : A i i = -A j j := eq_neg_of_add_eq_zero_left
      ((half_diagonal hd h A).symm.trans ht)
    rw [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne h,smul_zero]
    simp only [Matrix.mul_apply,sum_two hd h,Matrix.conjTranspose_apply,he,star_neg]
    ring

def center (A : Mat D) := A - (A.trace/2) • (1:Mat D)

theorem center_zero (hd : Fintype.card D = 2) (A : Mat D) : (center A).trace = 0 := by
  rw [center,trace_sub,trace_smul,trace_one,hd,smul_eq_mul]; norm_num

theorem center_normal (ha : Aᴴ*A=1) : (center A)ᴴ * center A = center A * (center A)ᴴ := by
  have hh := mul_eq_one_comm.mp ha
  simp only [center,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,
    ha,hh,smul_sub,smul_smul]
  rw [mul_comm (star _)]
  abel

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.sum_two
#print axioms Phase.Certification.Finite.half_diagonal
#print axioms Phase.Certification.Finite.anticommutator
#print axioms Phase.Certification.Finite.center_zero
#print axioms Phase.Certification.Finite.center_normal

