import CertFiniteDesign
import StopBridgeMatrixTest
import EchoCompletion

/-!
# Completing a contraction with one prepared output
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

theorem defect_pos (h : ‖A‖ ≤ 1) : ((1:Mat D)-Aᴴ*A).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  apply sub_nonneg.mpr
  have h1 := CStarAlgebra.star_mul_le_algebraMap_norm_sq A
  rw [Algebra.algebraMap_eq_smul_one] at h1
  refine h1.trans ?_
  have hh : ‖A‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
  simpa only [one_smul] using smul_le_smul_of_nonneg_right hh
    (show (0:Mat D) ≤ 1 from zero_le_one)

def fill (A Y : Mat D) : Mat (D × D) := choiOp A + Y ⊗ₖ (1 - Aᴴ*A)ᵀ

omit [DecidableEq D] in
theorem fold_state (Y R : Mat D) : traceOut (Y ⊗ₖ R) = Y.trace • R := by
  ext i j : 1
  simp only [traceOut,Matrix.trace,Matrix.of_apply,Matrix.kroneckerMap_apply,
    Matrix.diag_apply,Finset.sum_mul,Matrix.smul_apply,smul_eq_mul]

theorem fill_channel (h : ‖A‖ ≤ 1) (hy : Y.PosSemidef) (ht : Y.trace = 1) :
    Channel (fill A Y) ∧ choiOp A ≤ fill A Y := by
  have hp := hy.kronecker (defect_pos h).transpose
  refine ⟨⟨(choi_positive _).add hp,?_⟩,le_add_of_nonneg_right hp.nonneg⟩
  have add_out (C B : Mat (D × D)) : traceOut (C+B) = traceOut C + traceOut B := by
    ext i j : 1
    simp [traceOut,Finset.sum_add_distrib]
  rw [fill,add_out,fold_state,ht,one_smul,choiOp,fold_kets,← transpose_add,
    add_sub_cancel,transpose_one]

omit [DecidableEq D] in
theorem output_fill (Y R X : Mat D) :
    unitAmpApply (Y ⊗ₖ Rᵀ) X = (R*X).trace • Y := by
  ext i j : 1
  simp only [unitAmpApply,Matrix.of_apply,Matrix.kroneckerMap_apply,Matrix.transpose_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem noise_action (A Y X : Mat D) :
    unitAmpApply (fill A Y) X = A*X*Aᴴ + ((1-Aᴴ*A)*X).trace • Y := by
  rw [← unitAmpApply_choi,← output_fill]
  ext i j : 1
  simp only [fill,unitAmpApply,Matrix.of_apply,Matrix.add_apply,add_mul,Finset.sum_add_distrib]

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.defect_pos
#print axioms Phase.Certification.Finite.fold_state
#print axioms Phase.Certification.Finite.fill_channel
#print axioms Phase.Certification.Finite.output_fill
#print axioms Phase.Certification.Finite.noise_action

