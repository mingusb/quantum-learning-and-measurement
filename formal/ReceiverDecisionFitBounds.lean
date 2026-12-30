import ReceiverDecisionFit

/-!
# Two integer bounds on the weighted distances of the sampled field
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


theorem cover_block {ps : List Panel} {ds : List ℕ} {c : Point}
    (hc : Covers c ps ds) : blockSpeed c.center ps ≤ (ds.sum:ℝ) := by
  induction hc with
  | nil => simp [blockSpeed]
  | @cons ps ds p x h _ ih =>
    rw [blockSpeed,List.map_cons,List.sum_cons,List.sum_cons,Nat.cast_add,← along_rate,
      probe_center]
    exact add_le_add ((le_abs_self _).trans (h _)) ih

def fitUpper : ℕ := 1842787181095130028524276475

theorem center_bound : blockSpeed perfectTiming.fit.center template ≤ (fitUpper:ℝ) := by
  have h : enclosed perfectTiming.fit template (perfectRadii.map Radii.total) perfectRadii =
      true := by decide +kernel
  have he : (perfectRadii.map Radii.total).sum = fitUpper := by decide +kernel
  rw [← he]
  exact cover_block (enclosed_sound h)

theorem offset_bound (w : Fit) :
    (56794466232088:ℝ)*lowScale / units16 ≤ blockSpeed w template :=
  le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left scale_bounds.1
    (by norm_num)) (Nat.cast_nonneg _)) (all_offsets w)

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.cover_block
#print axioms QuantumLearning.Receiver.Decision.center_bound
#print axioms QuantumLearning.Receiver.Decision.offset_bound

