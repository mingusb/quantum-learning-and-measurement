import KerrInfallData

/-!
# Bounds on the horizon interval and the polar contribution to the proper time
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Timing

open Set Filter Topology
open MeasureTheory
open scoped Real
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

def corr (u : Momentum) (x : ℝ) := spin^2 * (Real.sin (latitude u x))^2

theorem exterior_radius : horizon spin ∈ Icc 1.71414 1.71415 := by
  have p := Real.sq_sqrt (show 0 ≤ 1-spin^2 by norm_num [spin])
  have q := Real.sqrt_nonneg (1-spin^2)
  unfold horizon spin at *
  constructor <;> nlinarith only [p,q]

theorem chart_inclusion {x : ℝ} (hx : x ∈ Icc 0 atH) : x ∈ chart := by
  exact chart_domain.cv.ordConnected.out chart_domain.zero horizon_interior.2.1 hx

theorem exterior_interval {x : ℝ} (hx : x ∈ Icc 0 atH) :
    radius x ∈ Icc 1.7 3800 := by
  unfold radius start
  have hh := hx.2
  unfold atH start at hh
  constructor <;> linarith only [exterior_radius.1,hh,hx.1]

theorem polar_limit {u : Momentum} (p : Example u) {x : ℝ} (hx : x ∈ Icc 0 atH) :
    corr u x ∈ Icc 0 0.00003 := by
  have h₁ := (phase_bounds p.toDrop (chart_inclusion hx)).2.1
  have h₂ : latPhase u x ^ 2 ≤ 4 := by
    rw [abs_lt] at h₁
    nlinarith only [h₁.1,h₁.2]
  have h₃ : Real.sin (latitude u x)^2 ≤ latitude u x^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  have h₄ : latitude u x^2 ≤ 0.000015*4 := by
    unfold latitude
    rw [mul_pow]
    exact mul_le_mul p.small h₂ (sq_nonneg _) (by norm_num)
  unfold corr spin
  exact ⟨by positivity,by linarith only [h₃,h₄]⟩

end QuantumLearning.Tidal.Flow.Timing

#print axioms QuantumLearning.Tidal.Flow.Timing.exterior_radius
#print axioms QuantumLearning.Tidal.Flow.Timing.chart_inclusion
#print axioms QuantumLearning.Tidal.Flow.Timing.exterior_interval
#print axioms QuantumLearning.Tidal.Flow.Timing.polar_limit

