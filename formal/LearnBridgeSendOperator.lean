import LearnBridgeFinitePolicy

/-!
# Effects on the accessible register act continuously on the joint state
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

open Probe Setting Joint
namespace Readout

theorem send_le (A : H →L[ℂ] G) : ‖send (E := E) A‖ ≤ ‖A‖ :=
  (action_bound (ContinuousLinearMap.id ℂ E) A).trans
    (mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le)

def sendL : (H →L[ℂ] G) →L[ℂ] (Joint E H →L[ℂ] Joint E G) :=
  LinearMap.mkContinuous
    { toFun := send
      map_add' := by
        intro A B
        apply Joint.ext
        intro x h
        simp only [add_apply,send_atom,atom_add]
      map_smul' := by
        intro c A
        apply Joint.ext
        intro x h
        simp only [RingHom.id_apply,smul_apply,send_atom,atom_smul] } 1
    (by intro A; rw [one_mul]; exact send_le A)

theorem send_one (v : Joint E H) : send (1:Op H) v = v := by
  have he : send (E := E) (1:Op H) = 1 := by
    apply Joint.ext
    intro x h
    rw [send_atom]
    rfl
  rw [he]
  rfl

theorem atom_eq {v w : Joint E H}
    (he : ∀ x h, inner ℂ (atom x h) v = inner ℂ (atom x h) w) : v = w := by
  have h : innerSL ℂ v = innerSL ℂ w := by
    apply Joint.ext
    intro x h
    exact (inner_conj_symm _ _).symm.trans ((congrArg (starRingEnd ℂ) (he x h)).trans
      (inner_conj_symm _ _))
  apply ext_inner_right ℂ
  intro u
  exact DFunLike.congr_fun h u

variable [CompleteSpace H] [CompleteSpace G]

theorem send_adjoint (A : H →L[ℂ] G) :
    (send (E := E) A).adjoint = send A.adjoint := by
  apply Joint.ext
  intro x u
  apply atom_eq
  intro y v
  rw [ContinuousLinearMap.adjoint_inner_right,send_atom,send_atom]
  simp only [atom,Completion.inner_coe,TensorProduct.inner_tmul,
    ContinuousLinearMap.adjoint_inner_right]

def effect (A : H →L[ℂ] G) := A.adjoint.comp A

theorem send_effect (A : H →L[ℂ] G) (v : Joint E H) :
    send (effect A) v = (send A).adjoint (send A v) := by
  rw [send_adjoint]
  have he : send (E := E) (effect A) = (send A.adjoint).comp (send A) := by
    apply Joint.ext
    intro x h
    rw [ContinuousLinearMap.comp_apply,send_atom,send_atom,send_atom]
    rfl
  exact DFunLike.congr_fun he v

#print axioms send_le
#print axioms send_adjoint
#print axioms send_effect

end Readout
end QuantumLearning.Control
