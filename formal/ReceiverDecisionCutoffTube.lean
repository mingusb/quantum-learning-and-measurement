import ReceiverDecisionCutoffVerify

/-!
# Independent Euclidean uncertainty disks before applying the Simpson weights
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift.Cutoff

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


abbrev Grid := Times fine
def size (i : Grid) := unitAction * (fine.get i).w
def sky (m : Mask) := space m fine unitAction
def tape (m : Mask) (z : Four ℂ) := field m fine unitAction z
def tube (δ : ℝ) : Set (Tape Grid) :=
  ⋂ i : Grid, (PiLp.projₗ 1 (𝕜:=ℝ) (fun _ : Grid => ℂ) i) ⁻¹'
    Metric.closedBall (finput i) (size i * (δ*mean))

theorem tube_mem (x : Tape Grid) (δ : ℝ) :
    x ∈ tube δ ↔ ∀ i, ‖x i-finput i‖ ≤ size i*(δ*mean) := by
  rw [tube,Set.mem_iInter]
  simp only [mem_preimage,Metric.mem_closedBall,dist_eq_norm]
  rfl

theorem disk_convex (δ : ℝ) : Convex ℝ (tube δ) :=
  convex_iInter fun _ => (convex_closedBall _ _).linear_preimage _

theorem durations : total fine = 1200 ∧ fine.all (fun a => 0 < a.w) = true := by
  decide +kernel

theorem weight (i : Grid) : unitAction ≤ size i := by
  have ha : 0 < (fine.get i).w :=
    of_decide_eq_true (List.all_eq_true.mp durations.2 _ (List.get_mem _ _))
  have hb : (1:ℝ) ≤ (fine.get i).w := by exact_mod_cast ha
  exact le_mul_of_one_le_right unit_pos.le hb

theorem disk_nonempty {δ : ℝ} (hd : 0 ≤ δ) : (tube δ).Nonempty := by
  refine ⟨finput,(tube_mem _ _).mpr (fun i => ?_)⟩
  rw [sub_self,norm_zero]
  exact mul_nonneg (unit_pos.le.trans (weight _)) (mul_nonneg hd mean_pos.le)

theorem error (i : Grid) (m : Mask) (z : Four ℂ) :
    ‖finput i-tape m z i‖ = size i * ‖residual m (fine.get i) z‖ := by
  change ‖size i • coord (fine.get i).e - size i • eval (basis m (fine.get i)) z‖ = _
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (unit_pos.le.trans (weight _))]
  rfl

end QuantumLearning.Receiver.Decision.Drift.Cutoff

#print axioms QuantumLearning.Receiver.Decision.Drift.Cutoff.tube_mem
#print axioms QuantumLearning.Receiver.Decision.Drift.Cutoff.disk_convex
#print axioms QuantumLearning.Receiver.Decision.Drift.Cutoff.durations
#print axioms QuantumLearning.Receiver.Decision.Drift.Cutoff.weight
#print axioms QuantumLearning.Receiver.Decision.Drift.Cutoff.disk_nonempty
#print axioms QuantumLearning.Receiver.Decision.Drift.Cutoff.error

