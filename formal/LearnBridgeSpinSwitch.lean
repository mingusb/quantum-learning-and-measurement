import LearnBridgeSpinSplit

/-!
# A single terminal contraction realizes both classical continuations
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
namespace Spin
open Probe Volterra Joint

variable {l b r t : ℝ} {j : Fin 3} {g : Choice}

open Setting
namespace Register

def switch (isY : Bool) (A B : H →L[ℂ] G) : Q H →L[ℂ] Q G :=
  Spin.join (A.comp (select isY true)) (B.comp (select isY false))

theorem switch_bound (isY : Bool) {A B : H →L[ℂ] G} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) :
    ‖switch isY A B‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro v
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [WithLp.prod_norm_sq_eq_of_L2,switch,fst_join,snd_join,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← select_norm isY v]
  exact add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) ((A.le_of_opNorm_le ha _).trans_eq (one_mul _)) 2)
    (pow_le_pow_left₀ (norm_nonneg _) ((B.le_of_opNorm_le hb _).trans_eq (one_mul _)) 2)

theorem first_switch (isY : Bool) (A B : H →L[ℂ] G) (v : Joint E (Q H)) :
    send first (send (switch isY A B) v) = send A (send (select isY true) v) := by
  have he : (send (E := E) first).comp (send (switch isY A B)) =
      (send A).comp (send (select isY true)) := by
    apply Joint.ext
    intro w h
    simp only [ContinuousLinearMap.comp_apply,send_atom]
    rfl
  exact DFunLike.congr_fun he v

theorem second_switch (isY : Bool) (A B : H →L[ℂ] G) (v : Joint E (Q H)) :
    send second (send (switch isY A B) v) = send B (send (select isY false) v) := by
  have he : (send (E := E) second).comp (send (switch isY A B)) =
      (send B).comp (send (select isY false)) := by
    apply Joint.ext
    intro w h
    simp only [ContinuousLinearMap.comp_apply,send_atom]
    rfl
  exact DFunLike.congr_fun he v

def run (S : Bath H 1) (A : H →L[ℂ] G) (M : Bath E a) (l r : ℝ) (v : E) :=
  ‖send A (evolve (interaction S M) l r (atom v S.e))‖^2

variable [CompleteSpace E] [CompleteSpace H]

theorem switch_run (S : Bath H 1) (C : Clock) (isY : Bool) (A B : H →L[ℂ] G)
    (M : Bath E a) (hl : l ≤ b) (hr : b ≤ r) (v : E) :
    run (expand S C isY b) (switch isY A B) M l r v =
      run S A M b r (outcome isY true (C.run M l b (prepare isY v))) +
      run S B M b r (outcome isY false (C.run M l b (prepare isY v))) := by
  rw [run,mass_split,first_switch,second_switch,
    select_run S C isY M hl hr,select_run S C isY M hl hr]
  rfl

#print axioms switch_bound
#print axioms switch_run

end Register
end Spin
end QuantumLearning.Control
