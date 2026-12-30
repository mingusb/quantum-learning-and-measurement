import CertFiniteWide

/-!
# Normalization of a single-column frame including the zero vector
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

variable [Subsingleton J] [Nonempty J]

omit [DecidableEq D] in
theorem ray_sq (V : Matrix D J ℂ) :
    Vᴴ * V = ((‖V‖ ^ 2:ℝ):ℂ) • (1:Mat J) := by
  obtain ⟨j⟩ := ‹Nonempty J›
  let z := (Vᴴ*V) j j
  have he : Vᴴ * V = z • (1:Mat J) := by
    ext a b : 1
    rw [Subsingleton.elim a j,Subsingleton.elim b j,Matrix.smul_apply,Matrix.one_apply_eq,
      smul_eq_mul,mul_one]
  have hz : 0 ≤ z := (posSemidef_conjTranspose_mul_self V).diag_nonneg
  have hr : (z.re:ℂ) = z := Complex.ext rfl (Complex.nonneg_iff.mp hz).2
  have ht := Matrix.l2_opNorm_conjTranspose_mul_self V
  rw [he,norm_smul,norm_one,mul_one,← sq,← hr,Complex.norm_of_nonneg
    (Complex.nonneg_iff.mp hz).1] at ht
  rw [he,← ht,hr]

omit [DecidableEq D] in
theorem ray_unit (U V : Matrix D J ℂ) (hu : Uᴴ*U=1) :
    ∃ R : Matrix D J ℂ, Rᴴ*R=1 ∧ V = (‖V‖:ℂ) • R := by
  by_cases h : V = 0
  · exact ⟨U,hu,by rw [h,norm_zero,Complex.ofReal_zero,zero_smul]⟩
  have hn : (‖V‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
  refine ⟨(‖V‖:ℂ)⁻¹ • V, ?_,(smul_inv_smul₀ hn V).symm⟩
  rw [conjTranspose_smul,Complex.star_def,map_inv₀,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,ray_sq,Complex.ofReal_pow,smul_smul,smul_smul,
    ← sq,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hn),one_smul]

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.ray_sq
#print axioms Phase.Certification.Finite.ray_unit

