import CertFiniteRay

/-!
# Four-term polarization for rectangular matrices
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

theorem sum_conj : ∑ j : Colour, conj (phase j) = 0 := by
  simp [Colour,Fin.sum_univ_succ,phase]

theorem sum_conj_sq : ∑ j : Colour, conj (phase j) * conj (phase j) = 0 := by
  simp [Colour,Fin.sum_univ_succ,phase]

def blend (U W : Matrix D J ℂ) (j : Colour) := U + phase j • W

omit [DecidableEq D] [DecidableEq J] [Fintype J] in
theorem polar_term (U W : Matrix D J ℂ) (A : Mat D) (j : Colour) :
    conj (phase j) • ((blend U W j)ᴴ * A * (blend U W j)) =
      conj (phase j) • (Uᴴ*A*U + Wᴴ*A*W) +
      (conj (phase j)*conj (phase j)) • (Wᴴ*A*U) + Uᴴ*A*W := by
  simp only [blend,conjTranspose_add,conjTranspose_smul,Complex.star_def,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_smul]
  rw [phase_unit,mul_comm (conj _) (phase _),phase_unit,one_smul,mul_one]
  abel

omit [DecidableEq D] [DecidableEq J] [Fintype J] in
theorem polar (U W : Matrix D J ℂ) (A : Mat D) :
    ∑ j : Colour, conj (phase j) • ((blend U W j)ᴴ * A * (blend U W j)) =
      (4:ℂ) • (Uᴴ*A*W) := by
  simp only [polar_term,Finset.sum_add_distrib,← Finset.sum_smul,sum_conj,sum_conj_sq,
    zero_smul,zero_add,Finset.sum_const,Finset.card_univ,Colour,Fintype.card_fin]
  norm_cast

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.sum_conj
#print axioms Phase.Certification.Finite.sum_conj_sq
#print axioms Phase.Certification.Finite.polar_term
#print axioms Phase.Certification.Finite.polar

