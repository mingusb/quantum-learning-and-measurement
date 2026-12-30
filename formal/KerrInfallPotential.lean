import KerrInfallData

/-!
# Factoring the Kerr radial potential for the merged and recoiling particles
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Timing

open Set Filter Topology
open MeasureTheory
open scoped Real
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

def tail (u : Momentum) (r : ℝ) :=
  (0.49*u.e^2 + carter u) - (0.49*binding u + carter u / 2)*r -
    0.49*carter u / (2*r)

def reduced (u : Momentum) (r : ℝ) := binding u * r - tail u r / r^2

theorem potential_identity {u : Momentum} (p : Drop u) {r : ℝ} (hr : 0 < r) :
    radial spin u.e u.l (carter u) r = 2*r^3 * (1 - reduced u r) := by
  rw [p.axial]
  unfold radial spin reduced tail binding
  field_simp
  ring

theorem tail_bound {u : Momentum} (p : Example u) {r : ℝ} (hr : r ∈ Icc 1.7 3800) :
    tail u r ∈ Icc 0.45 0.491 := by
  have hy : 0 < r := by linarith only [hr.1]
  have hq : 0 ≤ carter u := sq_nonneg _
  have hc : 0 ≤ binding u := by linarith only [p.bound.1]
  have hs : 0.49*binding u + carter u / 2 ≤ 0.0000082 := by
    linarith only [p.bound.2,p.small]
  have hp := mul_le_mul hs hr.2 hy.le (by norm_num)
  have hj : 0.49*carter u / (2*r) ≤ 0.000003 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [p.small,hr.1]
  have h₁ : 0 ≤ 0.49*carter u / (2*r) := by positivity
  have h₂ : 0 ≤ (0.49*binding u + carter u / 2)*r := by positivity
  unfold tail
  constructor
  · linarith only [p.energy.1,hq,hp,hj]
  · linarith only [p.energy.2,p.small,h₁,h₂]

theorem linear_bound {u : Momentum} (p : Example u) {r : ℝ} (hr : r ∈ Icc 1.7 3800) :
    binding u * r ∈ Icc 0 0.005 := by
  have hy : 0 ≤ r := by linarith only [hr.1]
  have hc : 0 ≤ binding u := by linarith only [p.bound.1]
  refine ⟨by positivity,?_⟩
  exact (mul_le_mul p.bound.2 hr.2 hy (by norm_num)).trans (by norm_num)

end QuantumLearning.Tidal.Flow.Timing

#print axioms QuantumLearning.Tidal.Flow.Timing.potential_identity
#print axioms QuantumLearning.Tidal.Flow.Timing.tail_bound
#print axioms QuantumLearning.Tidal.Flow.Timing.linear_bound

