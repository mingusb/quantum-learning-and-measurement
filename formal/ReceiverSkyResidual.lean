import ReceiverSkyDifference
import ReceiverSkyTransfer

/-!
# The exact error in resolving two retarded solar phases
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

abbrev runAt (last p : ℝ) := Uniform.experiment last p
abbrev middleAt (last p : ℝ) := middle (last-finish) p

lemma same_span (last p q : ℝ) :
    (runAt last p).T = (runAt last q).T := rfl

lemma same_size (last p q : ℝ) :
    (runAt last p).A = (runAt last q).A := by
  simp only [runAt,Uniform.experiment,Uniform.window,solar,Orbit.limit,Orbit.strength]

theorem detailed_difference (last p q : ℝ) (z : ℂ) :
    let P := runAt last p
    let Q := runAt last q
    let W := runAt last (gapPhase p q)
    ‖P.endpoint z-Q.endpoint z-‖gap p q‖ • pull (shear W.E W.T) z‖ ≤
        6*W.ξ^2*‖gap p q‖*‖z‖ := by
  intro P Q W
  have hd : ∀ t, P.E t-Q.E t = ‖gap p q‖ • W.E t := gap_wave (last-finish) p q
  have rel := transfer_bound P Q W ‖gap p q‖ (norm_nonneg (gap p q))
    (same_span last p (gapPhase p q)) (same_span last q (gapPhase p q))
    (same_size last p (gapPhase p q)) (same_size last q (gapPhase p q)) hd z
  exact rel

theorem strong_axis (last p : ℝ) :
    let W := runAt last p
    12*W.ξ^2 < W.magnitude := by
  intro W
  have h := Uniform.ceiling_size (solar (last-finish) p) (in_band (last-finish) p)
  have g := Uniform.floor_shear (solar (last-finish) p) (in_band (last-finish) p)
  exact strong_bound W h g

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.same_span
#print axioms QuantumLearning.Receiver.Decision.Sky.same_size
#print axioms QuantumLearning.Receiver.Decision.Sky.detailed_difference
#print axioms QuantumLearning.Receiver.Decision.Sky.strong_axis
