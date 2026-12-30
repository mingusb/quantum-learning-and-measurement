import CertFiniteQubit

/-!
# Exact qubit radius at the normalized trace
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

theorem trace_center (hd : Fintype.card D = 2) (ha : Aᴴ*A=1) :
    ((center A)ᴴ * center A).trace = (2:ℂ) * (1 - ↑(‖A.trace/2‖ ^ 2)) := by
  simp only [center,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,
    ha,trace_sub,trace_smul,trace_conjTranspose,trace_one,hd,smul_eq_mul]
  rw [Complex.ofReal_pow,← Complex.conj_mul']
  simp only [Complex.star_def,map_div₀,map_ofNat,Nat.cast_ofNat]
  ring

theorem twice (hd : Fintype.card D = 2) (ha : Aᴴ*A=1) :
    (center A)ᴴ * center A + (center A)ᴴ * center A =
      (2:ℂ) • ((1-((‖A.trace/2‖ ^ 2 : ℝ) : ℂ)) • (1:Mat D)) := by
  have h := anticommutator hd (center_zero hd A)
  rw [← center_normal ha,trace_center hd ha,mul_smul] at h
  exact h

theorem center_radius (hd : Fintype.card D = 2) (ha : Aᴴ*A=1) :
    ‖center A‖ ^ 2 = 1 - ‖A.trace/2‖^2 := by
  let : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  have h0 := (posSemidef_conjTranspose_mul_self (center A)).trace_nonneg
  rw [trace_center hd ha] at h0
  have hi := (Complex.nonneg_iff.mp h0).1
  rw [two_mul,Complex.add_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re] at hi
  have hh := twice hd ha
  rw [← two_smul ℂ] at hh
  have he := smul_right_injective (Mat D) (show (2:ℂ) ≠ 0 by norm_num) hh
  rw [sq,← Matrix.l2_opNorm_conjTranspose_mul_self,he,norm_smul,norm_one,
    mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by linarith only [hi])]

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.trace_center
#print axioms Phase.Certification.Finite.twice
#print axioms Phase.Certification.Finite.center_radius

