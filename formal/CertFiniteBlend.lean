import CertFinitePolar

/-!
# Exact average energy of a polarized vector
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

omit [DecidableEq D] [DecidableEq J] [Fintype J] in
theorem blend_total (U W : Matrix D J ℂ) :
    ∑ j, (blend U W j)ᴴ * blend U W j = (4:ℂ) • (Uᴴ * U + Wᴴ * W) := by
  have hs : ∑ j : Colour, phase j = 0 := by simp [Colour,Fin.sum_univ_succ,phase]
  simp only [blend,conjTranspose_add,conjTranspose_smul,Complex.star_def,Matrix.add_mul,
    Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_smul,phase_unit,one_smul,
    Finset.sum_add_distrib,← Finset.sum_smul,hs,sum_conj,zero_smul,add_zero,zero_add]
  simp only [Finset.sum_const,Finset.card_univ,Colour,Fintype.card_fin]
  norm_cast

omit [DecidableEq D] in
theorem blend_power [Nonempty J] [Subsingleton J] (hu : Uᴴ*U=1) (hw : Wᴴ*W=1) :
    ∑ j, ‖blend U W j‖^2 = 8 := by
  have he := blend_total U W
  simp only [hu,hw,ray_sq,← Finset.sum_smul] at he
  obtain ⟨j⟩ := ‹Nonempty J›
  have hi := congrArg (fun M : Mat J => M j j) he
  simp only [Matrix.smul_apply,Matrix.one_apply_eq,Matrix.add_apply,smul_eq_mul,mul_one] at hi
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,hi]
  norm_num

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.blend_total
#print axioms Phase.Certification.Finite.blend_power

