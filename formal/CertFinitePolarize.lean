import CertFiniteBlend

/-!
# A normalized phase term retains half the off-diagonal norm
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

open QuantumLearning.CombFactor (Ket act)
variable {κ : Type} [Fintype κ]

variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

variable {F : Matrix D T ℂ}
open Module (finrank)
open QuantumLearning.CombFactor (act_mul)

variable {U W : Matrix D J ℂ}

omit [DecidableEq D] in
theorem polar_norm (U W : Matrix D J ℂ) (A : Mat D) :
    4 * ‖Uᴴ*A*W‖ ≤ ∑ j, ‖(blend U W j)ᴴ * A * blend U W j‖ := by
  have hh := norm_sum_le (Finset.univ : Finset Colour)
    fun j => conj (phase j) • ((blend U W j)ᴴ * A * blend U W j)
  rw [polar] at hh
  simpa only [norm_smul,Complex.norm_conj,phase_norm,one_mul,Complex.norm_ofNat] using hh

omit [DecidableEq D] in
theorem normalize_eval (R : Matrix D J ℂ) (A : Mat D) (t : ℝ) :
    ‖((t:ℂ) • R)ᴴ * A * ((t:ℂ) • R)‖ = t^2 * ‖Rᴴ*A*R‖ := by
  rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,norm_smul,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,← mul_assoc,← sq,sq_abs]

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.polar_norm
#print axioms Phase.Certification.Finite.normalize_eval

