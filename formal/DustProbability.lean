import DustSeconds

/-!
# Area of the accepted impact parameters for the full equation of motion
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

def reference (r : ℝ) := Metric.closedBall (0:ℂ) r
def meets (r : ℝ) := transport ⁻¹' reference r

theorem impact_member {z : ℂ} {r : ℝ} : z ∈ impact r ↔ ‖z‖ ≤ 2*r := by
  rw [impact,Metric.mem_closedBall,dist_zero_right]

theorem reference_member {z : ℂ} {r : ℝ} : z ∈ reference r ↔ ‖z‖ ≤ r := by
  rw [reference,Metric.mem_closedBall,dist_zero_right]

theorem meets_member {z : ℂ} {r : ℝ} : z ∈ meets r ↔ ‖endpoint z‖ ≤ r :=
  reference_member

theorem meets_meas (r : ℝ) : MeasurableSet (meets r) :=
  measurableSet_closedBall.preimage transport.continuous_of_finiteDimensional.measurable

theorem outside (z : ℂ) : ‖z‖ ≤ 2*‖endpoint z‖ := by
  obtain ⟨h,hx,hv⟩ := motion z
  have ht := right_mem_Icc.mpr duration_pos.le
  have he : ‖endpoint z-z‖ ≤ (finish^2*amplitude)*(2*‖z‖) := by
    rw [endpoint,motion_eq h earth_continuous hx hv ht,add_sub_cancel_left]
    exact evolve_bound earth_small.bound (by positivity) earth_small.size
      (earth_small.separation_bound earth_half h hx hv) ht
  have hr := abs_le.mp ((abs_norm_sub_norm_le _ _).trans he)
  unfold finish amplitude at hr
  linarith only [hr.1,norm_nonneg z]

theorem enclosed (r : ℝ) : meets r ⊆ impact r := by
  intro z hz
  exact impact_member.mpr ((outside z).trans
    (mul_le_mul_of_nonneg_left (meets_member.mp hz) (by norm_num)))

theorem reference_inside {r : ℝ} (hr : 0 < r) : reference r ⊆ impact r :=
  Metric.closedBall_subset_closedBall (by linarith)

theorem area_meets {r : ℝ} (hr : 0 < r) :
    volume.real (meets r) = detPlane⁻¹*(r^2*Real.pi) := by
  have hp : LinearMap.det transport ≠ 0 := area_positive.ne'
  have hr' : volume.real (reference r) = r^2*Real.pi := disk_area hr.le
  rw [← hr',measureReal_def,meets,Measure.addHaar_preimage_linearMap volume hp,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [← detPlane,abs_of_pos (inv_pos.mpr area_positive),measureReal_def]

theorem net_fraction {r : ℝ} (hr : 0 < r) :
    fraction r (reference r) = 1/4 ∧ fraction r (meets r) = 1/(4*detPlane) := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hd := area_positive
  simp only [fraction,area_meets hr,reference,impact,disk_area hr.le,
    disk_area (show (0:ℝ) ≤ 2*r by positivity)]
  constructor <;> field_simp
  all_goals ring

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.impact_member
#print axioms QuantumLearning.Receiver.Grain.reference_member
#print axioms QuantumLearning.Receiver.Grain.meets_member
#print axioms QuantumLearning.Receiver.Grain.meets_meas
#print axioms QuantumLearning.Receiver.Grain.outside
#print axioms QuantumLearning.Receiver.Grain.enclosed
#print axioms QuantumLearning.Receiver.Grain.reference_inside
#print axioms QuantumLearning.Receiver.Grain.area_meets
#print axioms QuantumLearning.Receiver.Grain.net_fraction

