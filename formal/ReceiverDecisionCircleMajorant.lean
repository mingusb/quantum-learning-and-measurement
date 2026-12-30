import ReceiverDecisionCircleResidual

/-!
# A bound on the action of the two residual waveforms
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

open QuantumLearning.Receiver.Grain

def fitCost := minor * (leading + curvatureCost * (leading*swing^2/2))

theorem slot_bound (i : Tick) (b : Bool) :
    ‖circular 0 (i,b)-steady midValue (i,b)‖ ≤
    weight i * (minor*(turn i + curvatureCost*(turn i)^3)) := by
  change ‖weight i • orbitWave (pulseAngle 0 (i,b)) - weight i • midValue‖ ≤ _
  have he : |pulseAngle 0 (i,b)| = turn i := by
    cases b <;> simp [pulseAngle,abs_of_nonneg (turn_bounds i).1]
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (weight_pos _)]
  apply mul_le_mul_of_nonneg_left _ (weight_pos _).le
  exact (distance_residual _).trans_eq (by rw [he])

theorem fit_cost : ‖circular 0-steady midValue‖ ≤ fitCost := by
  rw [PiLp.norm_eq_of_L1,Fintype.sum_prod_type,fitCost,← moment_three,← moment_one,
    Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Fintype.sum_bool]
  simp only [PiLp.sub_apply]
  exact (add_le_add (slot_bound i true) (slot_bound i false)).trans_eq (by ring)

theorem fit_numeric : fitCost ≤ 10193/10^38 := by
  have hu := pow_le_pow_left₀ swing_range.1 swing_range.2 2
  have hl := leading_range.2
  have he := mul_le_mul hl hu (sq_nonneg swing) (by norm_num)
  have h1 : leading + curvatureCost * (leading*swing^2/2) ≤
      52121122/10^41 + 3336/1000 * ((52121122/10^41)*(199099/10^7:ℝ)^2/2) := by
    unfold curvatureCost
    linarith only [hl,he]
  unfold fitCost
  exact (mul_le_mul_of_nonneg_left h1 axis_positive.2.le).trans
    (by linarith only [axis_limits.2.2.2])

theorem opposition_bound :
    separation (circular 0) constantSky ≤ 10193/10^38 := by
  have hx : steady midValue ∈ constantSky := ⟨_,rfl⟩
  have hh := Metric.infDist_le_dist_of_mem (x:=circular 0) hx
  rw [dist_eq_norm] at hh
  exact (min_le_left _ _).trans (hh.trans (fit_cost.trans fit_numeric))

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.slot_bound
#print axioms QuantumLearning.Receiver.Decision.fit_cost
#print axioms QuantumLearning.Receiver.Decision.fit_numeric
#print axioms QuantumLearning.Receiver.Decision.opposition_bound

