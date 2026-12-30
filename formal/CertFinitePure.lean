import CertFiniteCentered

/-!
# A trace-norm lower bound for two rank-one projections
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

theorem cubic_norm (ha : A.IsHermitian) {s : ℝ} (hs : 0 ≤ s)
    (hc : A*A*A = (s : ℂ) • A) : ‖A‖^2 ≤ s := by
  have he := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [ha.eq] at he
  have hf := Matrix.l2_opNorm_conjTranspose_mul_self (A*A)
  rw [conjTranspose_mul,ha.eq,← Matrix.mul_assoc (A*A),hc,Matrix.smul_mul,
    norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs] at hf
  by_cases hz : ‖A*A‖ = 0
  · rw [sq,← he,hz]; exact hs
  · rw [sq,← he]
    exact le_of_eq (mul_right_cancel₀ hz hf.symm)

theorem sharp_trace (ha : A.IsHermitian) {s : ℝ} (hs : 0 ≤ s)
    (hc : A*A*A = (s : ℂ) • A) (ht : (A*A).trace.re = 2*s) :
    Real.sqrt s ≤ traceNorm A / 2 := by
  have hh : ‖A‖ ≤ Real.sqrt s := Real.le_sqrt_of_sq_le (cubic_norm ha hs hc)
  have he : 2*s ≤ Real.sqrt s * traceNorm A := by
    refine le_trans (b := ‖A‖ * traceNorm A) ?_
      (mul_le_mul_of_nonneg_right hh (traceNorm_nonneg _))
    rw [← ht]
    exact channel_pair_estimate A A
  rcases hs.eq_or_lt with h | h
  · rw [← h,Real.sqrt_zero]
    exact div_nonneg (traceNorm_nonneg _) (by norm_num)
  · apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr h)
    rw [← sq,Real.sq_sqrt hs]
    linarith only [he]

omit [DecidableEq D] in
theorem difference_cube {p : ℂ} (ha : A*A=A) (hx : X*X=X)
    (haa : A*X*A = p • A) (hxx : X*A*X = p • X) :
    (A-X)*(A-X)*(A-X) = (1-p) • (A-X) := by
  simp only [Matrix.sub_mul,Matrix.mul_sub,ha,hx,haa,hxx,
    Matrix.mul_assoc A X X,Matrix.mul_assoc X A A,sub_smul,one_smul,smul_sub]
  abel

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.cubic_norm
#print axioms Phase.Certification.Finite.sharp_trace
#print axioms Phase.Certification.Finite.difference_cube

