import DustOrbit

/-!
# The two polarization components at a retarded phase
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1200000
namespace Orbit
variable (o : Orbit)

def strength : ℝ := 4 * o.weight * o.radius^2 * o.omega^4

def harmonic (c t : ℝ) : ℂ :=
  ⟨(1+c^2)*Real.cos (2*t), 2*c*Real.sin (2*t)⟩

theorem polar (c t : ℝ) :
    ((Real.cos t:ℂ) + Complex.I*c*(Real.sin t:ℂ))^2 -
    (-(Real.sin t:ℂ) + Complex.I*c*(Real.cos t:ℂ))^2 = harmonic c t := by
  have H := Real.sin_sq_add_cos_sq t
  apply Complex.ext <;>
    simp only [harmonic, sq, Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.neg_re,Complex.neg_im,Real.cos_two_mul,Real.sin_two_mul]
  · linear_combination -(1+c^2)*H
  · ring

theorem retarded (t : ℝ) : o.incident t = (o.strength:ℂ) * harmonic o.aspect (o.angle t) := by
  rw [incident,binary,sky,speed,strength,← polar]
  push_cast
  ring

theorem polar_norm (c t : ℝ) :
    ‖harmonic c t‖^2 = (2*c)^2 + ((1-c^2)*Real.cos (2*t))^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,harmonic]
  dsimp
  linear_combination 4*c^2 * Real.sin_sq_add_cos_sq (2*t)

theorem minimum_amplitude (t : ℝ) :
    |o.strength| * |2*o.aspect| ≤ ‖o.incident t‖ := by
  rw [retarded,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  gcongr
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,polar_norm]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Orbit

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.Orbit.polar
#print axioms QuantumLearning.Receiver.Grain.Orbit.retarded
#print axioms QuantumLearning.Receiver.Grain.Orbit.polar_norm
#print axioms QuantumLearning.Receiver.Grain.Orbit.minimum_amplitude

