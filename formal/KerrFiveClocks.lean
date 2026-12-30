import KerrReturnDays
import KerrInfallDays
import KerrMetricRun

/-!
# The first return and first crossing times for all five motions
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Timing

open Set Filter Topology
open MeasureTheory
open scoped Real
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

def TimedReturn (l days : ℝ) : Prop :=
  Returns l ∧
  pathAt l (clock l (extent l)) = start ∧
  (∀ t ∈ Ioo 0 (clock l (extent l)), pathAt l t < start) ∧
  |day * clock l (extent l) - days| < 0.0005

def TimedCrossing (u : Momentum) : Prop :=
  Plunges u ∧
  plungeR u (proper u atH) = horizon spin ∧
  (∀ t ∈ Ico 0 (proper u atH), horizon spin < plungeR u t) ∧
  |day * proper u atH - 27.1073| < 0.00005

theorem first_return {l d : ℝ} (h : incoming l)
    (hd : |day * clock l (extent l) - d| < 0.0005) : TimedReturn l d := by
  refine ⟨control h,(returns h).2.2.2.2.1,?_,hd⟩
  intro t ht
  have hx := clock_hit h (show t ∈ Icc 0 (clock l (extent l)) from ⟨ht.1.le,ht.2.le⟩)
  have hl : -extent l < phaseAt l t := by
    apply (increasing_clock h).lt_iff_lt.mp
    rw [hx,show clock l (-extent l) = 0 by simp [clock]]
    exact ht.1
  have hu : phaseAt l t < extent l := by
    apply (increasing_clock h).lt_iff_lt.mp
    rw [hx]
    exact ht.2
  have hp := mul_pos (sub_pos.mpr hu) (sub_pos.mpr hl)
  unfold pathAt swing start
  linarith only [hp,extent_sq h]

theorem first_crossing {u : Momentum} (p : Example u) : TimedCrossing u := by
  refine ⟨plunges p.toDrop,(radial_times p.toDrop).2.1,?_,plunge_days p⟩
  intro t ht
  have h₁ : t ∈ Icc 0 (interiorTime u) := ⟨ht.1,(ht.2.trans (time_order p.toDrop).2).le⟩
  obtain ⟨hx,hxt,_⟩ := inverse_distance p.toDrop h₁
  have hm : distanceAt u t < atH :=
    ((primitive_strict (proper_reg p.toDrop)).lt_iff_lt hx horizon_interior.2.1).mp
      (show proper u (distanceAt u t) < proper u atH from hxt.symm ▸ ht.2)
  unfold plungeR
  rw [← horizon_interior.2.2]
  exact sub_lt_sub_left hm _

theorem all_five_clocks {b : ℝ} (h : |b| ≤ beta) :
    TimedReturn 6 54.522 ∧ TimedReturn (-6) 54.523 ∧
    TimedCrossing merged ∧ TimedCrossing (daughter b) ∧ TimedCrossing (daughter (-b)) ∧
    proper (daughter (-b)) atH = proper (daughter b) atH :=
  ⟨first_return (.inl rfl) rounded_returns.1,first_return (.inr rfl) rounded_returns.2,
   first_crossing merged_data,first_crossing (fragment_data h),
   first_crossing (fragment_data (by simpa only [abs_neg] using h)),(same_curve b).2.1⟩

theorem reported_days :
    TimedReturn 6 54.522 ∧ TimedReturn (-6) 54.523 ∧
    TimedCrossing merged ∧ TimedCrossing (daughter beta) ∧ TimedCrossing (daughter (-beta)) ∧
    proper (daughter (-beta)) atH = proper (daughter beta) atH :=
  all_five_clocks (by norm_num [beta])

end QuantumLearning.Tidal.Flow.Timing

#print axioms QuantumLearning.Tidal.Flow.Timing.first_return
#print axioms QuantumLearning.Tidal.Flow.Timing.first_crossing
#print axioms QuantumLearning.Tidal.Flow.Timing.all_five_clocks
#print axioms QuantumLearning.Tidal.Flow.Timing.reported_days

