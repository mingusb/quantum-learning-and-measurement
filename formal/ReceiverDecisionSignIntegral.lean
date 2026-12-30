import ReceiverDecisionSignEven

/-!
# The accumulated cost of the even response
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*}

def density_bound (P : Segment E H) (x y : E) (a t : ℝ) :=
  P.rate x y t * (2*Real.sin (a+expense P t x y))

theorem density_continuous (P : Segment E H) (x y : E) (a : ℝ) :
    Continuous (density_bound P x y a) := by
  have he : Continuous (fun t => expense P t x y) :=
    continuous_iff_continuousAt.mpr (fun t => (expense_deriv P x y t).continuousAt)
  exact (P.smooth x y).mul (continuous_const.mul (Real.continuous_sin.comp (continuous_const.add he)))

theorem density_value (P : Segment E H) (x y : E) (a : ℝ) :
    (∫ t in (0:ℝ)..P.time, density_bound P x y a t) =
      2*(Real.cos a - Real.cos (a + cost P x y)) := by
  let F := fun t => (-2:ℝ)*Real.cos (a+expense P t x y)
  have h (t : ℝ) : HasDerivAt F (density_bound P x y a t) t := by
    have hd := (((expense_deriv P x y t).const_add a).cos).const_mul (-2)
    convert hd using 1
    unfold density_bound
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((density_continuous P x y a).intervalIntegrable _ _)]
  simp only [F,expense,cost,intervalIntegral.integral_same,add_zero]
  ring

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.density_continuous
#print axioms QuantumLearning.Receiver.Decision.density_value

