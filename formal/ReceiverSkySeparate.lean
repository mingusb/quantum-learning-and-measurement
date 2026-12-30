import ReceiverSkyOpenSet

/-!
# An endpoint vector or the directional contact region can distinguish phases
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open MeasureTheory

variable {P Q W : Uniform.Run} {c : ℝ}
    (hc : 0 < c) (hc' : c ≤ 2) (hm : 12*W.ξ^2 < W.magnitude)
    (hd : ∀ z : ℂ, ‖P.endpoint z-Q.endpoint z-c • pull (shear W.E W.T) z‖ ≤
        6*W.ξ^2*c*‖z‖)

include hc hd in
theorem endpoint_lower (z : ℂ) :
    (W.magnitude-6*W.ξ^2)*c*‖z‖ ≤ ‖P.endpoint z-Q.endpoint z‖ := by
  have ha := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans (hd z))).1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,pull_norm] at ha
  unfold Uniform.Run.magnitude
  linarith only [ha]

include hc hm hd in
theorem phase_moves_endpoint {z : ℂ} (hz : z ≠ 0) : P.endpoint z ≠ Q.endpoint z := by
  have hm' : 0 < W.magnitude-6*W.ξ^2 := by linarith only [hm,sq_nonneg W.ξ]
  exact sub_ne_zero.mp (norm_pos_iff.mp
    ((mul_pos (mul_pos hm' hc) (norm_pos_iff.mpr hz)).trans_le (endpoint_lower hc hd z)))

include hc hc' hm hd in
theorem strict_contact (he : Q.ξ = W.ξ) :
    ‖P.endpoint (W.axis:ℂ)‖ < ‖Q.endpoint (W.axis:ℂ)‖ := by
  have hy := Q.close (W.axis:ℂ)
  rw [he,Circle.norm_coe,mul_one] at hy
  have hu := hd (W.axis:ℂ)
  rw [compress W,smul_smul,mul_neg,neg_smul,sub_neg_eq_add,Circle.norm_coe,mul_one] at hu
  exact shorter hc hc' (lt_of_le_of_lt (by positivity) hm)
    W.mag_bound.2 W.quarter hm (Circle.norm_coe _) hy hu

include hc hc' hm hd in
theorem labelled_difference (he : Q.ξ = W.ξ) {r : ℝ} (hr : 0 < r) :
    0 < volume (P.meets r \ Q.meets r) :=
  positive_difference hr (strict_contact hc hc' hm hd he)

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.endpoint_lower
#print axioms QuantumLearning.Receiver.Decision.Sky.phase_moves_endpoint
#print axioms QuantumLearning.Receiver.Decision.Sky.strict_contact
#print axioms QuantumLearning.Receiver.Decision.Sky.labelled_difference
