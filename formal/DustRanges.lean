import DustImpulse

/-!
# A band of orbital parameters at the stated distance
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1200000
namespace Orbit
variable (o : Orbit)

/-- A parameter box for the circular model, with time in seconds. -/
structure Band : Prop where
  strengthLo : 25/10^45 ≤ |o.strength|
  strengthHi : |o.strength| ≤ 30/10^45
  aspectLo : 9/100 ≤ |o.aspect|
  aspectHi : |o.aspect| ≤ 11/100
  frequency : |o.omega| ≤ 21/10^8

theorem ceiling (h : o.Band) : o.limit ≤ 3037/10^47 := by
  have hq := pow_le_pow_left₀ (abs_nonneg _) h.aspectHi 2
  rw [sq_abs] at hq
  apply le_trans (mul_le_mul h.strengthHi (add_le_add_right hq 1)
    (by positivity) (by positivity))
  norm_num

theorem minor (h : o.Band) : 225/10^47 ≤ |o.strength| * |o.aspect| := by
  apply le_trans _ (mul_le_mul h.strengthLo h.aspectLo (by norm_num) (abs_nonneg _))
  norm_num

theorem duration {t : ℝ} (h : o.Band) (ht : t ∈ Icc 0 finish) : t^2*o.limit ≤ 1/2 := by
  apply le_trans (mul_le_mul (pow_le_pow_left₀ ht.1 ht.2 2) (o.ceiling h)
    o.limit_nonneg (sq_nonneg _))
  norm_num [finish]

theorem arc_bound {t : ℝ} (h : o.Band) (ht : t ∈ Icc 0 finish) :
    o.limit * |o.omega| * t ≤ 6384 / 10^49 := by
  have hm := mul_le_mul (o.ceiling h) h.frequency (abs_nonneg _) (by norm_num)
  apply le_trans (mul_le_mul hm ht.2 ht.1 (by norm_num))
  norm_num [finish]

theorem bound_error {t : ℝ} (h : o.Band) (ht : t ∈ Icc 0 finish) :
    2*(t^2*o.limit)^2 ≤ t^2/10^75 := by
  have hu : t^2*o.limit^2 ≤ 1/(2*10^75) := by
    apply le_trans (mul_le_mul (pow_le_pow_left₀ ht.1 ht.2 2)
      (pow_le_pow_left₀ o.limit_nonneg (o.ceiling h) 2) (sq_nonneg _) (sq_nonneg _))
    norm_num [finish]
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg t)]

end Orbit

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.Orbit.ceiling
#print axioms QuantumLearning.Receiver.Grain.Orbit.minor
#print axioms QuantumLearning.Receiver.Grain.Orbit.duration
#print axioms QuantumLearning.Receiver.Grain.Orbit.arc_bound
#print axioms QuantumLearning.Receiver.Grain.Orbit.bound_error

