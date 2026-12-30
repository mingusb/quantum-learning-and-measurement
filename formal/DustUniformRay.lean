import DustUniformWindow
import DustAngleIntegral

/-!
# New contacts along each ray of the sampled disk
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


variable (p : Run)

open scoped Real

def along (a : Circle) (θ : ℝ) := ‖p.transport (ray a θ)‖
def fresh (a : Circle) (r : ℝ) : Set ℂ := rotation a ⁻¹' (p.meets r \ reference r)

theorem along_lower (a : Circle) (θ : ℝ) : 1/2 ≤ p.along a θ := by
  have h := p.outside (ray a θ)
  rw [ray_unit] at h
  rw [along,transport_apply]
  linarith

theorem along_pos (a : Circle) (θ : ℝ) : 0 < p.along a θ :=
  lt_of_lt_of_le (by norm_num) (p.along_lower a θ)

theorem on_ray (a : Circle) (r θ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (ρ,θ) ∈ around (p.fresh a r) ↔ ρ ∈ Ioc r (r / p.along a θ) := by
  change rotation a (Complex.polarCoord.symm (ρ,θ)) ∈ p.meets r \ reference r ↔ _
  rw [rotated_point,mem_sdiff,reference_member,not_le,norm_smul,ray_unit,Real.norm_eq_abs,
    abs_of_pos hρ,mul_one,meets,mem_preimage,reference_member,map_smul,norm_smul,
    Real.norm_eq_abs,abs_of_pos hρ,mem_Ioc,le_div_iff₀ (p.along_pos a θ),along,and_comm]

theorem fresh_meas (a : Circle) (r : ℝ) : MeasurableSet (p.fresh a r) :=
  ((p.meets_meas r).diff measurableSet_closedBall).preimage (rotation a).continuous.measurable

theorem fresh_inside (a : Circle) (r : ℝ) : p.fresh a r ⊆ impact r := by
  intro z hz
  change rotation a z ∈ p.meets r \ reference r at hz
  have he := impact_member.mp (p.enclosed r hz.1)
  rw [LinearIsometryEquiv.norm_map] at he
  exact impact_member.mpr he
end Run

end QuantumLearning.Receiver.Grain.Uniform

#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.along_lower
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.along_pos
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.on_ray
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.fresh_meas
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.fresh_inside

