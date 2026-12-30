import ReceiverDecisionCircleMoments

/-!
# Relating a phase of the experiment to any retarded solar orbit
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

open QuantumLearning.Receiver.Grain

def orbitWave (a : ℝ) : ℂ := ⟨major * Real.cos a, -minor * Real.sin a⟩

def pulseAngle (a : ℝ) (i : Times) : ℝ := if i.2 then a+turn i.1 else a-turn i.1

def circular (a : ℝ) : Tape Times :=
  WithLp.toLp 1 fun i => weight i.1 • orbitWave (pulseAngle a i)

def steady : ℂ →ₗ[ℝ] Tape Times where
  toFun z := WithLp.toLp 1 fun i => weight i.1 • z
  map_add' z v := by
    apply PiLp.ext
    intro i
    simp only [PiLp.add_apply,smul_add]
  map_smul' r z := by
    apply PiLp.ext
    intro i
    simp only [PiLp.smul_apply,RingHom.id_apply]
    exact smul_comm _ _ _

def constantSky := LinearMap.range steady
def middle (epoch phase : ℝ) := 2*(solar epoch phase).angle 50000

theorem midpoint_angles (e p : ℝ) (i : Times) :
    2*(solar e p).angle (sampleTime i) = pulseAngle (middle e p) i := by
  unfold sampleTime pulseAngle middle Orbit.angle solar turn
  split <;> ring

theorem physical_sampling (e p : ℝ) (i : Times) :
    circular (middle e p) i =
      (inertia/(2*reduced)*duration i.1) • (solar e p).incident (sampleTime i) := by
  rw [Orbit.retarded]
  change weight i.1 • orbitWave (pulseAngle (middle e p) i) = (inertia/(2*reduced)*duration i.1) •
    ((amplitude:ℂ)*Orbit.harmonic aspect ((solar e p).angle (sampleTime i)))
  rw [← midpoint_angles]
  apply Complex.ext <;>
    simp only [Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,
      Complex.ofReal_re,orbitWave,Orbit.harmonic,major,minor,duration,weight,base,unitAction] <;>
    ring

theorem every_phase (epoch a : ℝ) : ∃ p : ℝ, middle epoch p = a := by
  refine ⟨a/2 - rate*(epoch+50000-flight),?_⟩
  unfold middle Orbit.angle solar
  ring

theorem antipodal (a : ℝ) : circular (a+π) = -circular a := by
  apply PiLp.ext
  intro i
  have he : pulseAngle (a+π) i = pulseAngle a i + π := by
    unfold pulseAngle
    split <;> ring
  have hx : orbitWave (pulseAngle (a+π) i) = -orbitWave (pulseAngle a i) := by
    rw [he]
    apply Complex.ext <;> simp [orbitWave,Real.cos_add_pi,Real.sin_add_pi]
  change weight i.1 • orbitWave (pulseAngle (a+π) i) = _
  rw [hx,smul_neg]
  rfl

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.midpoint_angles
#print axioms QuantumLearning.Receiver.Decision.physical_sampling
#print axioms QuantumLearning.Receiver.Decision.every_phase
#print axioms QuantumLearning.Receiver.Decision.antipodal

