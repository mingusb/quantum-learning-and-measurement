import DustSector

/-!
# At least one of four rotations points into the compressed region
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

def tilt := rotation turn
def inward := {z : ℂ | (alignment z).re ≤ -threshold z}

theorem tilt_re (z : ℂ) : (alignment (tilt z)).re = (alignment z).im := by
  rw [tilt,rotation_step]
  simp

theorem tilt_im (z : ℂ) : (alignment (tilt z)).im = -(alignment z).re := by
  rw [tilt,rotation_step]
  simp

theorem component (a b c : ℝ) (h : 2*c^2 ≤ a*a+b*b) :
    a ≤ -c ∨ b ≤ -c ∨ -a ≤ -c ∨ -b ≤ -c := by
  by_contra! h'
  obtain ⟨p,q,r,s⟩ := h'
  have ha := mul_pos (show 0 < c+a by linarith) (show 0 < c-a by linarith)
  have hb := mul_pos (show 0 < c+b by linarith) (show 0 < c-b by linarith)
  nlinarith only [h,ha,hb]

theorem four_choices (z : ℂ) :
    z ∈ inward ∨ tilt z ∈ inward ∨ tilt (tilt z) ∈ inward ∨ tilt (tilt (tilt z)) ∈ inward := by
  have h := radial_bound z
  rw [Complex.sq_norm,Complex.normSq_apply] at h
  have h0 (w : ℂ) : threshold (tilt w) = threshold w := rotate_threshold w
  simp only [inward,mem_ofPred_eq,tilt_re,tilt_im,h0]
  exact component _ _ _ h

theorem inward_meas : MeasurableSet inward := by
  apply measurableSet_le
  · exact (show Continuous (fun z => (alignment z).re) by unfold alignment; fun_prop).measurable
  · exact (show Continuous (fun z => -threshold z) by unfold threshold; fun_prop).measurable

def band (a b : ℝ) := Metric.closedBall (0:ℂ) b \ Metric.closedBall 0 a
def sector (a b : ℝ) := band a b ∩ inward

theorem band_iff {z : ℂ} {a b : ℝ} : z ∈ band a b ↔ a < ‖z‖ ∧ ‖z‖ ≤ b := by
  simp only [band,mem_sdiff,Metric.mem_closedBall,dist_zero_right,not_le,and_comm]

theorem tilt_band {z : ℂ} {a b : ℝ} (hz : z ∈ band a b) : tilt z ∈ band a b := by
  rw [band_iff,LinearIsometryEquiv.norm_map]
  exact band_iff.mp hz

theorem sector_meas (a b : ℝ) : MeasurableSet (sector a b) :=
  (measurableSet_closedBall.diff measurableSet_closedBall).inter inward_meas

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.tilt_re
#print axioms QuantumLearning.Receiver.Grain.tilt_im
#print axioms QuantumLearning.Receiver.Grain.component
#print axioms QuantumLearning.Receiver.Grain.four_choices
#print axioms QuantumLearning.Receiver.Grain.inward_meas
#print axioms QuantumLearning.Receiver.Grain.band_iff
#print axioms QuantumLearning.Receiver.Grain.tilt_band
#print axioms QuantumLearning.Receiver.Grain.sector_meas

