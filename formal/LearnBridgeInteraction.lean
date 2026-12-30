import LearnBridgeTensorAction

/-!
# Bochner-measurable interaction on the joint Hilbert space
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
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
namespace Joint
open Probe Volterra
variable {l b r t : ℝ}

theorem action_sub (A C : E →L[ℂ] F) (B D : H →L[ℂ] G) :
    action A B - action C D = action (A-C) B + action C (B-D) := by
  apply ext
  intro v h
  simp only [sub_apply,add_apply,action_atom]
  rw [sub_eq_add_neg (A v),add_atom,sub_eq_add_neg (B h),atom_add,
    ← neg_one_smul ℂ (C v),smul_atom,← neg_one_smul ℂ (D h),atom_smul,
    neg_one_smul,neg_one_smul]
  abel

theorem continuous_action :
    Continuous (fun z : (E →L[ℂ] F) × (H →L[ℂ] G) => action z.1 z.2) := by
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨A,B⟩
  refine (tendsto_iff_norm_sub_tendsto_zero
    (f := fun z : (E →L[ℂ] F) × (H →L[ℂ] G) => action z.1 z.2)).mpr ?_
  let f := fun z : (E →L[ℂ] F) × (H →L[ℂ] G) => ‖z.1-A‖*‖z.2‖ + ‖A‖*‖z.2-B‖
  have hf : Continuous f := by unfold f; fun_prop
  have hz : f (A,B) = 0 := by simp [f]
  refine squeeze_zero (fun z => norm_nonneg (action z.1 z.2 - action A B)) ?_ (hz ▸ hf.tendsto (A,B))
  intro z
  rw [action_sub]
  exact (norm_add_le (action (z.1-A) z.2) (action A (z.2-B))).trans
    (add_le_add (action_bound (z.1-A) z.2) (action_bound A (z.2-B)))

def coupling (A : Op E) (B : Op H) := (-Complex.I) • action A B

theorem coupling_apply (A : Op E) (B : Op H) (v : E) (x : H) :
    coupling A B (atom v x) = (-Complex.I) • atom (A v) (B x) := by
  rw [coupling,smul_apply,action_atom]

def interaction (S : Bath H 1) (M : Bath E a) (t : ℝ) : Op (Joint E H) :=
  ∑ j, coupling (M.field j t) (S.field j t)

theorem interaction_generator (S : Bath H 1) (M : Bath E a) :
    Generator (interaction S M) (3*a) := by
  constructor
  · refine Finset.stronglyMeasurable_fun_sum
      (f := fun j t => coupling (M.field j t) (S.field j t)) univ ?_
    intro j _
    exact (continuous_action.comp_stronglyMeasurable
      ((M.bochner j).prodMk (S.bochner j))).const_smul (-Complex.I)
  intro t
  refine (norm_sum_le _ _).trans ?_
  have hh (j) : ‖coupling (M.field j t) (S.field j t)‖ ≤ a := by
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (M.bound j t)) ?_
    intro x
    rw [coupling,smul_apply,norm_smul,norm_neg,Complex.norm_I,one_mul]
    exact (action _ _).le_of_opNorm_le ((action_bound _ _).trans ((mul_le_of_le_one_right
      (norm_nonneg _) (S.bound j t)).trans (M.bound j t))) _
  exact (sum_le_sum (fun j _ => hh j)).trans_eq (by simp)

#print axioms continuous_action
#print axioms interaction_generator

end Joint
end QuantumLearning.Control
