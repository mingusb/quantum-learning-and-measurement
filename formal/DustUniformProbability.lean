import DustUniformRatio
import DustProbability

/-!
# Contact probability in the disk with twice the contact radius
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


variable (p : Run)

def meets (r : ℝ) := p.transport ⁻¹' reference r

theorem meets_member {z : ℂ} {r : ℝ} : z ∈ p.meets r ↔ ‖p.endpoint z‖ ≤ r :=
  reference_member

theorem meets_meas (r : ℝ) : MeasurableSet (p.meets r) :=
  measurableSet_closedBall.preimage p.transport.continuous_of_finiteDimensional.measurable

theorem outside (z : ℂ) : ‖z‖ ≤ 2*‖p.endpoint z‖ := by
  have he := (close p z).trans (mul_le_mul_of_nonneg_right p.quarter (norm_nonneg z))
  have hr := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans he)).1
  linarith only [hr,norm_nonneg z]

theorem enclosed (r : ℝ) : p.meets r ⊆ impact r := by
  intro z hz
  exact impact_member.mpr ((p.outside z).trans
    (mul_le_mul_of_nonneg_left (p.meets_member.mp hz) (by norm_num)))

theorem area_meets {r : ℝ} (hr : 0 < r) :
    volume.real (p.meets r) = p.detJ⁻¹*(r^2*Real.pi) := by
  have hp : LinearMap.det p.transport ≠ 0 := p.positive.ne'
  have hr' : volume.real (reference r) = r^2*Real.pi := disk_area hr.le
  rw [← hr',measureReal_def,meets,Measure.addHaar_preimage_linearMap volume hp,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [← detJ,abs_of_pos (inv_pos.mpr p.positive),measureReal_def]

theorem net_fraction {r : ℝ} (hr : 0 < r) :
    fraction r (reference r) = 1/4 ∧ fraction r (p.meets r) = 1/(4*p.detJ) := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hd := p.positive
  simp only [fraction,p.area_meets hr,reference,impact,disk_area hr.le,
    disk_area (show (0:ℝ) ≤ 2*r by positivity)]
  constructor <;> field_simp
  all_goals ring

theorem change_in_fraction {r : ℝ} (hr : 0 < r) :
    |fraction r (p.meets r) - fraction r (reference r) - energy p.E p.T/2| ≤ 4*p.ξ^3 := by
  rw [(p.net_fraction hr).1,(p.net_fraction hr).2]
  exact p.net_error
end Run

end QuantumLearning.Receiver.Grain.Uniform

#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.meets_member
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.meets_meas
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.outside
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.enclosed
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.area_meets
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.net_fraction
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.change_in_fraction

