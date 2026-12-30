import CertFinitePolarize

/-!
# Choosing one of four normalized phases uniformly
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

variable {U W : Matrix D J ℂ} [Nonempty J] [Subsingleton J]

omit [DecidableEq D] in
theorem phase_winner (hu : Uᴴ*U=1) (hw : Wᴴ*W=1)
    (R : Colour → Matrix D J ℂ)
    (hr : ∀ j, blend U W j = (‖blend U W j‖:ℂ) • R j) (A : Mat D) :
    Often (1/4) (fun j => ‖Uᴴ*A*W‖ / 2 ≤ ‖(R j)ᴴ * A * R j‖) := by
  let f := fun j => ‖(R j)ᴴ*A*R j‖
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hs : 4 * ‖Uᴴ*A*W‖ ≤ 8 * f i := by
    refine (polar_norm _ _ _).trans ?_
    rw [← blend_power hu hw,Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    conv_lhs => rw [hr j,normalize_eval]
    exact mul_le_mul_of_nonneg_left (hm j hj) (sq_nonneg _)
  intro g hg he
  have hh := he i (by change _ ≤ f i; linarith only [hs])
  rw [show (1/4:ℝ) * Fintype.card Colour = 1 by norm_num [Colour]]
  exact hh.trans (Finset.single_le_sum (fun j _ => hg j) hi)

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.phase_winner

