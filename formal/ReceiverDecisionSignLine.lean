import ReceiverDecisionThreshold

/-!
# A chord bound for two opposite perturbations at any intermediate time
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


open InnerProductGeometry
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem opposite_chord {u : ℝ → H} {A : ℝ} (ha : 0 ≤ A) (hb : A ≤ π/2)
    (hu : ∀ r, ‖u r‖ = 1) (hc : ∀ r s, ‖u r-u s‖ ≤ |r-s| * A) :
    ‖u 1-u (-1)‖ ≤ 2*Real.sin A := by
  rcases ha.eq_or_lt with he|hp
  · rw [← he,Real.sin_zero,mul_zero]
    simpa only [← he,mul_zero] using hc 1 (-1)
  let g := fun t : ℝ => u (t/A)
  have hh : UnitResponse g := by
    refine ⟨fun t => hu _,fun r s => ?_⟩
    refine (hc _ _).trans_eq ?_
    rw [← sub_div,abs_div,abs_of_pos hp,div_mul_cancel₀ _ hp.ne',Real.norm_eq_abs]
  have h := angle_bound hh A (-A)
  simp only [g,neg_div,div_self hp.ne',sub_neg_eq_add,Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg ha ha)] at h
  have hx := angle_nonneg (u 1) (u (-1))
  rw [← half_chord (hu _) (hu _)]
  exact mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(π/2) ≤ angle (u 1) (u (-1))/2) hb
    (by linarith only [h])) (by norm_num)

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.opposite_chord

