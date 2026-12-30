import DustUniformFrame

/-!
# The angular error to second order for every direction of the incident tide
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


variable (p : Run)

theorem mag_bound : 0 ≤ p.magnitude ∧ p.magnitude ≤ p.ξ/2 :=
  ⟨norm_nonneg _,p.shear_bound⟩

theorem ray_displacement (a : Circle) (θ : ℝ) : ‖p.endpoint (ray a θ)-ray a θ‖ ≤ p.ξ :=
  (p.close (ray a θ)).trans_eq (by rw [ray_unit,mul_one])

theorem ray_size (a : Circle) (θ : ℝ) : |p.along a θ - 1| ≤ p.ξ := by
  have h := (abs_norm_sub_norm_le _ _).trans (p.ray_displacement a θ)
  rw [ray_unit] at h
  exact h

theorem ray_square (a : Circle) (θ : ℝ) :
    9/16 ≤ (p.along a θ)^2 ∧ |(p.along a θ)^2-1| ≤ 9/4*p.ξ := by
  have h := p.ray_size a θ
  have g := abs_le.mp h
  have hl : 3/4 ≤ p.along a θ := by linarith only [g.1,p.quarter]
  have hu : |p.along a θ+1| ≤ 9/4 := by
    rw [abs_le]
    constructor <;> linarith only [hl,g.2,p.quarter]
  have he : p.along a θ ^ 2 - 1 = (p.along a θ+1)*(p.along a θ-1) := by ring
  rw [he,abs_mul]
  exact ⟨by linarith only [pow_le_pow_left₀ (by norm_num) hl 2],
    mul_le_mul hu h (abs_nonneg _) (by norm_num)⟩

theorem radial_miss (θ : ℝ) :
    |p.along p.axis θ ^ 2 - 1 + 2*p.magnitude*Real.cos (2*θ)| ≤ 5*p.ξ^2 := by
  let z := ray p.axis θ
  let d := p.endpoint z - z
  have hz : ‖z‖ = 1 := ray_unit _ _
  have hd : ‖d‖ ≤ p.ξ := p.ray_displacement _ _
  have hq : ‖(d-pull (shear p.E p.T) z)*conj z‖ ≤ 2*p.ξ^2 := by
    rw [norm_mul,Complex.norm_conj,hz,mul_one]
    exact (p.approximation z).trans_eq (by rw [hz,mul_one])
  have hu := (Complex.abs_re_le_norm _).trans hq
  have ha : pull (shear p.E p.T) z * conj z = p.alignment z := by
    unfold pull alignment
    ring
  have hp : (p.alignment z).re = -(p.magnitude * Real.cos (2*θ)) := p.radial_projection θ
  rw [sub_mul,ha,Complex.sub_re,hp,abs_le] at hu
  have he : p.along p.axis θ = ‖z+d‖ := by
    rw [show z+d = p.endpoint z by unfold d; abel]
    rfl
  rw [he,add_mag,hz,abs_le]
  constructor <;> linarith only [hu.1,hu.2,pow_le_pow_left₀ (norm_nonneg _) hd 2,sq_nonneg ‖d‖]

end Run

end QuantumLearning.Receiver.Grain.Uniform

#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.mag_bound
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.ray_displacement
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.ray_size
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.ray_square
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.radial_miss

