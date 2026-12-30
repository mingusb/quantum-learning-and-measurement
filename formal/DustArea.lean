import DustCover

/-!
# Uniform impact areas on the four rotated sectors
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

def turned (s : Set ℂ) := tilt ⁻¹' s

theorem turned_meas {s : Set ℂ} (h : MeasurableSet s) : MeasurableSet (turned s) :=
  h.preimage tilt.continuous.measurable

theorem turned_area {s : Set ℂ} (h : MeasurableSet s) :
    volume.real (turned s) = volume.real s :=
  tilt.measurePreserving.measureReal_preimage h.nullMeasurableSet

theorem covered (a b : ℝ) :
    let s := sector a b
    band a b ⊆ s ∪ (turned s ∪ (turned (turned s) ∪ turned (turned (turned s)))) := by
  intro s z hz
  rcases four_choices z with h|h|h|h
  · exact Or.inl ⟨hz,h⟩
  · exact Or.inr (Or.inl ⟨tilt_band hz,h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨tilt_band (tilt_band hz),h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨tilt_band (tilt_band (tilt_band hz)),h⟩))

theorem four_area (a b : ℝ) : volume.real (band a b) ≤ 4 * volume.real (sector a b) := by
  let s := sector a b
  have h : MeasurableSet s := sector_meas a b
  have hb : volume s ≠ ⊤ :=
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono
      (show s ⊆ Metric.closedBall (0:ℂ) b from fun _ hz => hz.1.1))
  have hfin {t : Set ℂ} (ht : MeasurableSet t) (hf : volume t ≠ ⊤) :
      volume (turned t) ≠ ⊤ := by
    rw [turned,tilt.measurePreserving.measure_preimage ht.nullMeasurableSet]
    exact hf
  have h1 := hfin h hb
  have h2 := hfin (turned_meas h) h1
  have h3 := hfin (turned_meas (turned_meas h)) h2
  refine (measureReal_mono (μ := volume) (covered a b) ?_).trans ?_
  · change volume (s ∪ (turned s ∪ (turned (turned s) ∪ turned (turned (turned s))))) ≠ ⊤
    finiteness
  · have u := measureReal_union_le (μ := volume) (turned (turned s)) (turned (turned (turned s)))
    have v := measureReal_union_le (μ := volume) (turned s) (turned (turned s) ∪ turned (turned (turned s)))
    have w := measureReal_union_le (μ := volume) s
      (turned s ∪ (turned (turned s) ∪ turned (turned (turned s))))
    linarith only [u,v,w,turned_area h,turned_area (turned_meas h),
      turned_area (turned_meas (turned_meas h))]

theorem disk_area {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall (0:ℂ) r) = r^2 * Real.pi := by
  rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]
  rfl

theorem segment_area {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b^2 - a^2)*Real.pi ≤ 4*volume.real (sector a b) := by
  have h := four_area a b
  rw [band,measureReal_sdiff (Metric.closedBall_subset_closedBall hab) measurableSet_closedBall measure_closedBall_lt_top.ne,
    disk_area ha,disk_area (ha.trans hab),← sub_mul] at h
  exact h

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.turned_meas
#print axioms QuantumLearning.Receiver.Grain.turned_area
#print axioms QuantumLearning.Receiver.Grain.covered
#print axioms QuantumLearning.Receiver.Grain.four_area
#print axioms QuantumLearning.Receiver.Grain.disk_area
#print axioms QuantumLearning.Receiver.Grain.segment_area

