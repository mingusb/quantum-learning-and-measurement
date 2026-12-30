import ReceiverSkySkyDisks

/-!
# Closest projection and phase envelope for an unknown direction
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver Metric

theorem radial_witness (C : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ z ∈ closedBall C r, ‖z‖ = max 0 (‖C‖-r) := by
  rcases le_or_gt ‖C‖ r with h|h
  · exact ⟨0,by simpa only [mem_closedBall,dist_zero_left] using h,
      by rw [norm_zero,max_eq_left (sub_nonpos.mpr h)]⟩
  have hn := hr.trans_lt h
  have hs : 0 ≤ 1-r/‖C‖ := sub_nonneg.mpr ((div_le_one hn).mpr h.le)
  refine ⟨(1-r/‖C‖) • C,?_,?_⟩
  · rw [mem_closedBall,dist_eq_norm,sub_smul,one_smul,sub_right_comm,sub_self,zero_sub,
      norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hr hn.le),
      div_mul_cancel₀ _ hn.ne']
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,max_eq_right (sub_nonneg.mpr h.le),
      sub_mul,one_mul,div_mul_cancel₀ _ hn.ne']

theorem static_least (C : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    Family.least (uncertainSky C r) ⊥ = response * max 0 (‖C‖-r) := by
  apply le_antisymm
  · obtain ⟨z,hz,he⟩ := radial_witness C hr
    have ha : skyAction z ∈ uncertainSky C r := ⟨z,hz,rfl⟩
    apply (Family.lower ⊥ ha).trans
    rw [Submodule.bot_coe,infDist_singleton,dist_zero_right,sky_intensity,he]
  · apply Family.greatest (sky_nonempty C hr)
    rintro _ ⟨z,hz,rfl⟩
    rw [Submodule.bot_coe,infDist_singleton,dist_zero_right,sky_intensity]
    rw [mem_closedBall,dist_comm,dist_eq_norm] at hz
    apply mul_le_mul_of_nonneg_left _ response_positive.le
    exact max_le (norm_nonneg _) ((sub_le_comm).mpr ((norm_sub_norm_le C z).trans hz))

theorem static_envelope (C : ℂ) (r : ℝ)
    (h : response * (‖C‖+r) ≤ π/2) :
    Family.Small (uncertainSky C r) ⊥ := by
  rintro _ ⟨z,hz,rfl⟩
  rw [Submodule.bot_coe,infDist_singleton,dist_zero_right,sky_intensity]
  rw [mem_closedBall,dist_eq_norm] at hz
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ response_positive.le
  linarith only [hz,norm_sub_norm_le z C]

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.radial_witness
#print axioms QuantumLearning.Receiver.Decision.Sky.static_least
#print axioms QuantumLearning.Receiver.Decision.Sky.static_envelope
