import LearnBridgeTotalLayers

/-!
# A binary acceptance effect gives a signed contraction
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace

theorem contraction_complete {A : H →L[ℂ] G} (hA : ‖A‖ ≤ 1) :
    ‖A.completion‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro x
  rw [one_mul]
  refine Completion.induction_on x (p := fun x => ‖A.completion x‖ ≤ ‖x‖)
    (isClosed_le A.completion.continuous.norm continuous_norm) ?_
  intro y
  rw [ContinuousLinearMap.completion_apply_coe,Completion.norm_coe,Completion.norm_coe]
  exact (A.le_of_opNorm_le hA _).trans_eq (one_mul _)

theorem signed_norm [CompleteSpace H] [CompleteSpace G]
    {A : H →L[ℂ] G} (hA : ‖A‖ ≤ 1) (y : H) :
    ‖A.adjoint (A y) + A.adjoint (A y) - y‖ ≤ ‖y‖ := by
  have ha := (ContinuousLinearMap.adjoint.norm_map A).le.trans hA
  have h : ‖A.adjoint (A y)‖ ≤ ‖A y‖ :=
    (A.adjoint.le_of_opNorm_le ha _).trans_eq (one_mul _)
  have hh := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_add_le _ _).trans (add_le_add h h)) 2
  apply le_of_sq_le_sq _ (norm_nonneg y)
  rw [norm_sub_sq (𝕜 := ℂ),inner_add_left,ContinuousLinearMap.adjoint_inner_left,
    map_add,inner_self_eq_norm_sq]
  linarith

theorem signed_inner_complete [CompleteSpace H] [CompleteSpace G]
    {A : H →L[ℂ] G} (hA : ‖A‖ ≤ 1) (x y : H) :
    ‖2 * inner ℂ (A x) (A y) - inner ℂ x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [two_mul,← ContinuousLinearMap.adjoint_inner_right,
    ← inner_add_right,← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (signed_norm hA y) (norm_nonneg _))

theorem signed_inner {A : H →L[ℂ] G} (hA : ‖A‖ ≤ 1) (x y : H) :
    ‖2 * inner ℂ (A x) (A y) - inner ℂ x y‖ ≤ ‖x‖ * ‖y‖ := by
  have h := signed_inner_complete (H := Completion H) (G := Completion G)
    (A := A.completion) (contraction_complete hA) (↑x : Completion H) (↑y : Completion H)
  simpa only [ContinuousLinearMap.completion_apply_coe,Completion.inner_coe,
    Completion.norm_coe] using h

#print axioms signed_norm
#print axioms signed_inner

end QuantumLearning.Control
