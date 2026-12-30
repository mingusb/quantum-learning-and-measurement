import DustShearAxes

/-!
# Contact gained or lost on measurable angular sectors of the impact disk
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

variable {z : ℂ} {x v : ℝ → ℂ} {r : ℝ}

theorem inward_distance (h : Trajectory vacuum earth finish x v) (hx : x 0 = z)
    (hv : v 0 = 0) (hz : z ∈ inward) : ‖x finish‖ ≤ (1-margin)*‖z‖ := by
  have hr := (abs_le.mp (final_error h hx hv)).2
  have hc : 1-midway+errorFraction ≤ 1-margin := by
    rw [fraction_value]
    norm_num [midway,margin]
  linarith only [hr,inward_prediction hz,mul_le_mul_of_nonneg_right hc (norm_nonneg z)]

theorem outward_distance (h : Trajectory vacuum earth finish x v) (hx : x 0 = z)
    (hv : v 0 = 0) (hz : tilt (tilt z) ∈ inward) : (1+margin)*‖z‖ ≤ ‖x finish‖ := by
  have hr := (abs_le.mp (final_error h hx hv)).1
  have hc : 1+margin ≤ 1+midway-errorFraction := by
    rw [fraction_value]
    norm_num [midway,margin]
  linarith only [hr,outward_prediction hz,mul_le_mul_of_nonneg_right hc (norm_nonneg z)]

def gained (r : ℝ) : Set ℂ := sector r ((1+gap)*r)
def lost (r : ℝ) : Set ℂ := turned (turned (sector ((1-gap)*r) r))

theorem closer (hr : 0 < r) (hz : z ∈ gained r)
    (h : Trajectory vacuum earth finish x v) (hx : x 0 = z) (hv : v 0 = 0) :
    r < ‖z‖ ∧ ‖x finish‖ < r := by
  obtain ⟨hl,hu⟩ := band_iff.mp hz.1
  refine ⟨hl,(inward_distance h hx hv hz.2).trans_lt ?_⟩
  refine (mul_le_mul_of_nonneg_left hu (by norm_num [margin])).trans_lt ?_
  rw [← mul_assoc]
  exact (mul_lt_mul_of_pos_right (show (1-margin)*(1+gap) < 1 by norm_num [margin,gap]) hr).trans_eq
    (one_mul _)

theorem further (hr : 0 < r) (hz : z ∈ lost r)
    (h : Trajectory vacuum earth finish x v) (hx : x 0 = z) (hv : v 0 = 0) :
    ‖z‖ ≤ r ∧ r < ‖x finish‖ := by
  change tilt (tilt z) ∈ sector ((1-gap)*r) r at hz
  have hb := band_iff.mp hz.1
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map] at hb
  refine ⟨hb.2,lt_of_lt_of_le ?_ (outward_distance h hx hv hz.2)⟩
  have hc : 1 < (1+margin)*(1-gap) := by norm_num [margin,gap]
  have he := mul_lt_mul_of_pos_right hc hr
  rw [one_mul,mul_assoc] at he
  exact he.trans (mul_lt_mul_of_pos_left hb.1 (by norm_num [margin]))

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.inward_distance
#print axioms QuantumLearning.Receiver.Grain.outward_distance
#print axioms QuantumLearning.Receiver.Grain.closer
#print axioms QuantumLearning.Receiver.Grain.further

