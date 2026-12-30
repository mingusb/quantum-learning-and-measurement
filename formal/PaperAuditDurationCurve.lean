import ResetBridgePerformance
import ResetBridgeTariff

/-!
# The two limiting contrasts for a repeated qubit phase
-/

open Filter Topology
noncomputable section
namespace QuantumLearning.PaperAudit.Durations

open QuantumLearning.GatePair

set_option maxHeartbeats 850000
variable {z ε : ℝ}

theorem curve_limit : Tendsto Tree.curve atTop (𝓝 1) := by
  have h : Tendsto (fun z : ℝ => Real.exp (-(z ^ 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
  unfold Tree.curve
  simpa only [sub_zero, Real.sqrt_one] using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub h).sqrt

theorem declared_limit (hz : 0 ≤ z) (q b : Bool) :
    Tendsto (fun m => (Setup.repeated z m).performance q b true) atTop (𝓝 0) := by
  have ht := (Setup.simultaneous hz true q false b).1.div_atTop Tree.sqrt_log_unbounded
  refine ht.congr' ?_
  filter_upwards [Tree.sqrt_log_unbounded.eventually (eventually_gt_atTop 0)] with m hm
  exact mul_div_cancel_left₀ _ (ne_of_gt hm)

end QuantumLearning.PaperAudit.Durations

#print axioms QuantumLearning.PaperAudit.Durations.curve_limit
#print axioms QuantumLearning.PaperAudit.Durations.declared_limit
