import ReceiverSkyRotation
import ReceiverSkyCrossing

/-!
# Reversing the tide by advancing the orbit a quarter turn
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Tidal.Flow

def arrivals (last p r : ℝ) := Grain.fraction r ((Uniform.experiment last p).meets r)

lemma orbit_reversal (e p t : ℝ) :
    (solar e (p+π/2)).incident t = -(solar e p).incident t := by
  rw [Orbit.retarded,Orbit.retarded]
  have h : 2*(solar e (p+π/2)).angle t = 2*(solar e p).angle t + π := by
    simp only [solar,Orbit.angle]
    ring
  change (amplitude:ℂ) * Orbit.harmonic aspect ((solar e (p+π/2)).angle t) =
    -((amplitude:ℂ) * Orbit.harmonic aspect ((solar e p).angle t))
  rw [← mul_neg]
  apply congrArg ((amplitude:ℂ) * ·)
  apply Complex.ext <;> simp only [Orbit.harmonic,h,Real.cos_add_pi,
    Real.sin_add_pi,Complex.neg_re,Complex.neg_im,mul_neg]

theorem opposite_counts (last p : ℝ) {r : ℝ} (hr : 0 < r) :
    arrivals last (p+π/2) r = arrivals last p r := by
  have H : ∀ t, (Uniform.experiment last (p+π/2)).E t = -(Uniform.experiment last p).E t :=
    orbit_reversal (last-finish) p
  exact turn_counts (p:=Uniform.experiment last p) (q:=Uniform.experiment last (p+π/2))
    rfl H hr

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.orbit_reversal
#print axioms QuantumLearning.Receiver.Decision.Sky.opposite_counts
