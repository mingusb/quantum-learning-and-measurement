import DustQuadrupole

/-!
# An arbitrary orbital phase, light travel time and receiving epoch
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

structure Orbit where
  radius : ℝ
  omega : ℝ
  aspect : ℝ
  phase : ℝ
  epoch : ℝ
  delay : ℝ
  weight : ℝ

namespace Orbit
variable (o : Orbit)

def angle (t : ℝ) := o.phase + o.omega * (o.epoch + t - o.delay)

def sky (t : ℝ) : ℂ :=
  o.radius * ((Real.cos (o.angle t):ℂ) + Complex.I*o.aspect*(Real.sin (o.angle t):ℂ))

def speed (t : ℝ) : ℂ :=
  (o.radius:ℂ)*o.omega * (-(Real.sin (o.angle t):ℂ) + Complex.I*o.aspect*(Real.cos (o.angle t):ℂ))

def source (t : ℝ) : ℂ := o.weight * (o.sky t * o.sky t)

def incident : ℝ → ℂ := binary o.sky o.speed o.omega o.weight

theorem angle_rate (t : ℝ) : HasDerivAt o.angle o.omega t := by
  have h := ((((hasDerivAt_id' t).const_add o.epoch).sub_const o.delay).const_mul
    o.omega).const_add o.phase
  simpa only [mul_one,angle] using! h

theorem sky_rate (t : ℝ) : HasDerivAt o.sky (o.speed t) t := by
  have h := o.angle_rate t
  convert (h.cos.ofReal_comp.fun_add (h.sin.ofReal_comp.const_mul (Complex.I*o.aspect))).const_mul
    (o.radius:ℂ) using 1
  · rfl
  unfold speed
  push_cast
  ring

theorem speed_rate (t : ℝ) : HasDerivAt o.speed (-((o.omega:ℂ)^2)*o.sky t) t := by
  have h := o.angle_rate t
  convert (h.sin.ofReal_comp.neg.fun_add
    (h.cos.ofReal_comp.const_mul (Complex.I*o.aspect))).const_mul
    ((o.radius:ℂ)*o.omega) using 1
  · rfl
  unfold sky
  push_cast
  ring

theorem radiates : Radiates o.source o.incident := quadrupole o.weight o.sky_rate o.speed_rate

end Orbit

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.Orbit.angle_rate
#print axioms QuantumLearning.Receiver.Grain.Orbit.sky_rate
#print axioms QuantumLearning.Receiver.Grain.Orbit.speed_rate
#print axioms QuantumLearning.Receiver.Grain.Orbit.radiates

