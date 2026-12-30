import ReceiverSkyConstantInput

/-!
# A calibrated and an uncalibrated comparison of two predicted mass distributions
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

/-- Equal prior success when the rest of the predicted field is known,
the common component has been subtracted and the remaining offset lies in N. -/
def achievable (A B : ℂ) (N : Submodule ℝ (Tape Times)) (p : ℝ) : Prop :=
  ∃ (u : Times → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
      ∀ x ∈ N, p ≤ average_success (tide_reading hu M) (skyAction B - skyAction A) x

def calibrated (A B : ℂ) :=
  (1+Real.sin (min (response * ‖B-A‖) (π/2)))/2

theorem catalog_odds (A B : ℂ) (p : ℝ) :
    (achievable A B ⊥ p ↔ p ≤ calibrated A B) ∧
    (achievable A B constantSky p ↔ p ≤ 1/2) := by
  have hn : skyAction (B-A) ∈ constantSky := sky_member _
  unfold achievable
  rw [← map_sub,probability,probability]
  unfold odds separation
  rw [Submodule.bot_coe,Metric.infDist_singleton,dist_zero_right,sky_intensity,
      Metric.infDist_zero_of_mem hn]
  have hz : clip 0 = 0 := min_eq_left (by positivity)
  rw [hz,Real.sin_zero,add_zero]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem distinguishable (A B : ℂ) :
    (∃ p, 1/2 < p ∧ achievable A B ⊥ p) ↔ A ≠ B := by
  constructor
  · rintro ⟨p,hp,h⟩ rfl
    have hv := (catalog_odds A A p).1.mp h
    rw [calibrated,sub_self,norm_zero,mul_zero,min_eq_left (by positivity),Real.sin_zero,add_zero] at hv
    exact hp.not_ge hv
  · intro hab
    have hn : 0 < ‖B-A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hab))
    have hu : min (response * ‖B-A‖) (π/2) < π :=
      (min_le_right _ _).trans_lt (by linarith only [Real.pi_pos])
    have hs := Real.sin_pos_of_pos_of_lt_pi
      (lt_min (mul_pos response_positive hn) (by positivity)) hu
    exact ⟨calibrated A B,by unfold calibrated; linarith only [hs],
      (catalog_odds A B _).1.mpr le_rfl⟩

/-- Known contributions cancel from the two-hypothesis decision. -/
theorem shared_sky (A B C : ℂ) (N : Submodule ℝ (Tape Times)) (p : ℝ) :
    achievable (C+A) (C+B) N p ↔ achievable A B N p := by
  unfold achievable
  rw [← map_sub,← map_sub,add_sub_add_left_eq_sub]

theorem indistinguishable {α : Type} [Fintype α] (R : Sensor (Tape Times) α) {A B : ℂ}
    (h : A = B) (x : Tape Times) :
    R.law (x + skyAction A) = R.law (x + skyAction B) := by rw [h]

theorem advantage_estimate (A B : ℂ) (h : response * ‖B-A‖ ≤ π/2) :
    let d := response * ‖B-A‖
    d/2 - d^3/4 ≤ calibrated A B - 1/2 ∧ calibrated A B - 1/2 ≤ d/2 := by
  intro d
  have hp : 0 ≤ d := mul_nonneg response_positive.le (norm_nonneg _)
  have hx := tangent hp h
  have hc := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=d)) hp
  rw [calibrated,min_eq_left h]
  change d/2 - d^3/4 ≤ (1+Real.sin d)/2 - 1/2 ∧ (1+Real.sin d)/2 - 1/2 ≤ d/2
  exact ⟨by linarith only [hx,hc],by linarith only [Real.sin_le hp]⟩

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.catalog_odds
#print axioms QuantumLearning.Receiver.Decision.Sky.distinguishable
#print axioms QuantumLearning.Receiver.Decision.Sky.shared_sky
#print axioms QuantumLearning.Receiver.Decision.Sky.indistinguishable
#print axioms QuantumLearning.Receiver.Decision.Sky.advantage_estimate
