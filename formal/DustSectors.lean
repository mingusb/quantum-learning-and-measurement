import DustCompression

/-!
# The probabilities of two explicit sets under a uniform disk of impact parameters
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

def impact (r : ℝ) := Metric.closedBall (0:ℂ) (2*r)
def fraction (r : ℝ) (s : Set ℂ) := volume.real s / volume.real (impact r)
def sectorFloor : ℝ := 118/10^37

theorem gained_set (r : ℝ) (hr : 0 < r) :
    MeasurableSet (gained r) ∧ gained r ⊆ impact r := by
  refine ⟨sector_meas _ _,fun z hz => ?_⟩
  rw [impact,Metric.mem_closedBall,dist_zero_right]
  exact (band_iff.mp hz.1).2.trans
    (mul_le_mul_of_nonneg_right (by norm_num [gap]) hr.le)

theorem lost_set (r : ℝ) (hr : 0 < r) :
    MeasurableSet (lost r) ∧ lost r ⊆ impact r := by
  refine ⟨turned_meas (turned_meas (sector_meas _ _)),fun z hz => ?_⟩
  change tilt (tilt z) ∈ sector ((1-gap)*r) r at hz
  have hu := (band_iff.mp hz.1).2
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map] at hu
  rw [impact,Metric.mem_closedBall,dist_zero_right]
  linarith

theorem fraction_lb {r : ℝ} (hr : 0 < r) {s : Set ℂ} {q : ℝ}
    (hq : 16*sectorFloor < q) (h : q * (r^2 * Real.pi) ≤ 4 * volume.real s) :
    sectorFloor < fraction r s := by
  rw [fraction,impact,disk_area (by positivity)]
  apply (lt_div_iff₀ (by positivity)).mpr
  have hp := mul_lt_mul_of_pos_right hq (show 0 < r^2*Real.pi by positivity)
  linarith only [hp,h]

theorem gained_mass {r : ℝ} (hr : 0 < r) : sectorFloor < fraction r (gained r) := by
  apply fraction_lb hr (q := (1+gap)^2 - 1) (by norm_num [sectorFloor,gap])
  have hl := segment_area hr.le (show r ≤ (1+gap)*r by
    linarith only [mul_nonneg (by norm_num [gap] : 0 ≤ gap) hr.le])
  unfold gained
  convert hl using 1
  ring

theorem lost_mass {r : ℝ} (hr : 0 < r) : sectorFloor < fraction r (lost r) := by
  apply fraction_lb hr (q := 1-(1-gap)^2) (by norm_num [sectorFloor,gap])
  rw [lost,turned_area (turned_meas (sector_meas _ _)),turned_area (sector_meas _ _)]
  have hl := segment_area (show 0 ≤ (1-gap)*r from
    mul_nonneg (by norm_num [gap]) hr.le) (show (1-gap)*r ≤ r by
      linarith only [mul_nonneg (by norm_num [gap] : 0 ≤ gap) hr.le])
  convert hl using 1
  ring

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.gained_set
#print axioms QuantumLearning.Receiver.Grain.lost_set
#print axioms QuantumLearning.Receiver.Grain.fraction_lb
#print axioms QuantumLearning.Receiver.Grain.gained_mass
#print axioms QuantumLearning.Receiver.Grain.lost_mass

