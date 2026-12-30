import ReceiverDecisionSignIntegral

/-!
# One exposure with the two signs and the null input
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {c : E → E → ℝ} {P : Segment E H}

def bend_at (P : Segment E H) (x h : E) (t : ℝ) :=
  bend (P.state (x+h) t) (P.state (x-h) t) (P.state x t)

def vel_at (P : Segment E H) (x : E) (t : ℝ) :=
  velocity (P.energy x t) (P.state x t)

theorem bend_one (hP : AffineDrive P) (r : AffineRun E H (fun z => P.state z 0) c)
    (x h : E) (hc : c (x+h) x + cost P (x+h) x ≤ π/2) :
    ‖bend_at P x h P.time‖ ≤ ‖bend_at P x h 0‖ +
      2*(Real.cos (c (x+h) x) - Real.cos (c (x+h) x + cost P (x+h) x)) := by
  rw [← density_value]
  apply integrated_distance
    (v:=fun t => bend (vel_at P (x+h) t) (vel_at P (x-h) t) (vel_at P x t))
    P.duration (density_continuous _ _ _ _)
  · intro t ht
    exact ((P.solution (x+h) t ht).add (P.solution (x-h) t ht)).sub
      ((P.solution x t ht).add (P.solution x t ht))
  · intro t ht
    exact mul_nonneg (hP.positive _ _ t ht)
      ((norm_nonneg _).trans (signs_open hP r hc ht))
  · intro t ht
    apply (bend_speed hP x h ht _ _ _).trans
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (signs_open hP r hc ht) (hP.positive _ _ _ ht)) (norm_nonneg _)

theorem second_bound {f : E → H} (r : AffineRun E H f c) (x h : E)
    (hc : c (x+h) x ≤ π/2) :
    ‖bend (f (x+h)) (f (x-h)) (f x)‖ ≤ 2*(1-Real.cos (c (x+h) x)) := by
  induction r with
  | start u hu => simp [bend]
  | control U _ ih =>
    simp only [bend,← map_add,← map_sub,U.norm_map]
    exact ih hc
  | @expose P hP c r ih =>
    have hp : 0 ≤ cost P (x+h) x :=
      expense_pos hP _ _ (right_mem_Icc.mpr P.duration)
    have h0 : ‖bend_at P x h 0‖ ≤ 2*(1-Real.cos (c (x+h) x)) :=
      ih ((le_add_of_nonneg_right hp).trans hc)
    exact (bend_one hP r _ _ hc).trans
      ((add_le_add_left h0 _).trans_eq (by ring))

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.bend_one
#print axioms QuantumLearning.Receiver.Decision.second_bound

