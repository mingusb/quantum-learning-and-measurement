import LearnBridgeSpinSelect

/-!
# Propagating the untouched part of the register through the remaining slots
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
variable [CompleteSpace E] [CompleteSpace H]

variable (S : Bath H 1) (C : Clock) (Yread : Bool) (M : Bath E a)

omit [CompleteSpace E] in
theorem late_select (ht : b ≤ t) (pos : Bool) (v : Joint E (Q H)) :
    send (select Yread pos) (interaction (expand S C Yread b) M t v) =
      interaction S M t (send (select Yread pos) v) := by
  simp only [interaction,sum_apply,map_sum,coupling,op_smul,map_smul,
    late S C Yread ht,select_action]

omit [CompleteSpace E] in
theorem last_run (hr : b ≤ r) (pos : Bool) (v : Joint E (Q H)) :
    send (select Yread pos) (evolve (interaction (expand S C Yread b) M) b r v) =
      evolve (interaction S M) b r (send (select Yread pos) v) :=
  evolve_intertwine (interaction_generator _ _) (interaction_generator _ _) hr _
    (fun _ ht => late_select S C Yread M ht.1 pos) v

theorem select_run (hl : l ≤ b) (hr : b ≤ r) (pos : Bool) (v : E) :
    send (select Yread pos)
      (evolve (interaction (expand S C Yread b) M) l r (atom v (expand S C Yread b).e)) =
      evolve (interaction S M) b r
        (atom (outcome Yread pos (C.run M l b (prepare Yread v))) S.e) := by
  rw [evolve_split (interaction_generator _ _) hl hr,first_run S C Yread M hl,
    last_run S C Yread M hr,select_place]

#print axioms select_run

end Register
end Spin
end QuantumLearning.Control
