import KerrKilling

/-!
# Unit timelike normalization along the complete ingoing path
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open MeasureTheory

def metricSq (u : Momentum) (x : ℝ) :=
  -del (radius x)/sigma u x * (omega1 u x)^2 + 2*inwardRate u x*omega1 u x +
    sigma u x * (angular u x / sigma u x)^2 + belt u x/sigma u x * (omega2 u x)^2

variable {u : Momentum} {x : ℝ}

theorem radial_balance (p : Drop u) (h : x ∈ chart) :
    -del (radius x)*ratio u x^2 - 2*Real.sqrt (factor u x)*ratio u x = -term u x := by
  linear_combination -ratio u x * rationalized p h - regular_product p h

theorem angular_balance (p : Drop u) (h : x ∈ chart) :
    angular u x^2 + belt u x*(-spin*u.e)^2 = term u x - sigma u x := by
  rw [angular_identity p h]
  unfold flatten term sigma belt
  linear_combination spin^2*u.e^2 * Real.sin_sq_add_cos_sq (latitude u x)

theorem unit_time (p : Drop u) (h : x ∈ chart) :
    metricSq u x = -1 := by
  have hs := (sigma_bound u h).1
  have hm : sigma u x * metricSq u x =
      -del (radius x)*(omega1 u x)^2 - 2*Real.sqrt (factor u x)*omega1 u x +
      (angular u x^2 + belt u x*(omega2 u x)^2) := by
    unfold metricSq inwardRate
    field_simp
    ring
  rw [(forms u h).1,(forms u h).2,radial_balance p h,angular_balance p h] at hm
  apply mul_left_cancel₀ hs.ne'
  linarith only [hm]

theorem measured_radial (p : Drop u) {t : ℝ} (h : t ∈ Icc 0 (interiorTime u)) :
    plungeV u t = inwardRate u (distanceAt u t) := by
  unfold plungeV inwardRate
  rw [proper_inverse p (inverse_distance p h).1,neg_div]

end QuantumLearning.Tidal.Flow

#print axioms QuantumLearning.Tidal.Flow.radial_balance
#print axioms QuantumLearning.Tidal.Flow.angular_balance
#print axioms QuantumLearning.Tidal.Flow.unit_time
#print axioms QuantumLearning.Tidal.Flow.measured_radial

