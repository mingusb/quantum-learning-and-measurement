import CertFiniteCantelli

/-!
# Uniform projection probability for a vector and attainment of a matrix norm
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

omit [DecidableEq D] in
theorem attain_norm [Nonempty J] (M : Matrix D J ℂ) :
    ∃ x : Ket J, ‖x‖ = 1 ∧ ‖act M x‖ = ‖M‖ := by
  have hc : Continuous (fun x : Ket J => ‖act M x‖) :=
    (Matrix.toEuclideanLin M).continuous_of_finiteDimensional.norm
  obtain ⟨x,hx,hm⟩ := (isCompact_sphere (0:Ket J) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  rw [Metric.mem_sphere,dist_zero_right] at hx
  refine ⟨x,hx,le_antisymm ((channel_eval_le M x).trans_eq (by rw [hx,mul_one])) ?_⟩
  apply channel_norm_of_unit (norm_nonneg _)
  intro y hy
  exact hm (by rw [Metric.mem_sphere,dist_zero_right,hy])

omit [DecidableEq T] in
theorem projection (h : ∀ i j, ‖F i j‖ = 1) (y : Ket D) :
    Often (4/13) (fun x : Draw D =>
      Real.sqrt (dim T / (3*dim D)) * ‖y‖ ≤ ‖act (frame F x)ᴴ y‖) := by
  have ht : 0 ≤ dim T / dim D := by unfold dim; positivity
  have hh := cantelli _ (mul_nonneg ht (sq_nonneg _)) (flat_mean h y) (flat_second h y)
  refine hh.mono fun x hx => ?_
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,Real.sq_sqrt (by unfold dim; positivity)]
  exact (le_of_eq (by ring)).trans hx

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.attain_norm
#print axioms Phase.Certification.Finite.projection

