import ReceiverSkyAperture

/-!
# Error-free size thresholds for four S2 comparisons and one static Virgo example
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open Drift

theorem sizeFree : thresholdBand rawS2 (nuisance knownOnly) (42173/1000) (42174/1000) := by
  apply valid_band (by norm_num)
  · change gain _ * s2Distance knownOnly < π/2
    unfold gain
    linarith only [s2Free.2,Real.pi_gt_d20]
  · change π/2 ≤ gain _ * s2Distance knownOnly
    unfold gain
    linarith only [s2Free.1,Real.pi_lt_d20]

theorem sizeFlat : thresholdBand rawS2 (nuisance Drift.offset) (105555/1000) (105556/1000) := by
  apply valid_band (by norm_num)
  · change gain _ * s2Distance Drift.offset < π/2
    unfold gain
    linarith only [s2Flat.2,Real.pi_gt_d20]
  · change π/2 ≤ gain _ * s2Distance Drift.offset
    unfold gain
    linarith only [s2Flat.1,Real.pi_lt_d20]

theorem sizeLine : thresholdBand rawS2 (nuisance Drift.drift) (287885/1000) (287886/1000) := by
  apply valid_band (by norm_num)
  · change gain _ * s2Distance Drift.drift < π/2
    unfold gain
    linarith only [s2Line.2,Real.pi_gt_d20]
  · change π/2 ≤ gain _ * s2Distance Drift.drift
    unfold gain
    linarith only [s2Line.1,Real.pi_lt_d20]

theorem sizeCurve : thresholdBand rawS2 (nuisance S2.quadratic) (814207/1000) (814208/1000) := by
  apply valid_band (by norm_num)
  · change gain _ * s2Distance S2.quadratic < π/2
    unfold gain
    linarith only [s2Curve.2,Real.pi_gt_d20]
  · change π/2 ≤ gain _ * s2Distance S2.quadratic
    unfold gain
    linarith only [s2Curve.1,Real.pi_lt_d20]

theorem sizeVirgo :
    thresholdBand (skyAction virgo) ⊥ (9218865/100) (9218866/100) := by
  have ha := mul_lt_mul_of_pos_left virgo_strength.1 response_positive
  have hb := mul_lt_mul_of_pos_left virgo_strength.2 response_positive
  apply valid_band (by norm_num)
  · rw [Submodule.bot_coe,Metric.infDist_singleton,dist_zero_right,sky_intensity,gain]
    linarith only [hb,response_bounds.2,Real.pi_gt_d20]
  · rw [Submodule.bot_coe,Metric.infDist_singleton,dist_zero_right,sky_intensity,gain]
    linarith only [ha,response_bounds.1,Real.pi_lt_d20]

/-- At the same size of 106 micrometres, the two alternatives involving
S2 permit a perfect decision with an arbitrary constant background. In that
background class even Virgo's nonzero constant prediction is unidentifiable. -/
theorem contrast :
    errorFree 106 rawS2 (nuisance Drift.offset) ∧
    ¬ errorFree 106 rawS2 (nuisance Drift.drift) ∧
    (∀ d : ℝ, 0 ≤ d → ¬ errorFree d (skyAction virgo) constantSky) ∧
    (∀ p, achievable 0 virgo constantSky p ↔ p ≤ 1/2) := by
  exact ⟨sizeFlat.2 _ (by norm_num),sizeLine.1 _ (by norm_num) (by norm_num),
    fun _ hd => no_size_for_static virgo hd,virgo_detection.2.2⟩

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.sizeFree
#print axioms QuantumLearning.Receiver.Decision.Sky.sizeFlat
#print axioms QuantumLearning.Receiver.Decision.Sky.sizeLine
#print axioms QuantumLearning.Receiver.Decision.Sky.sizeCurve
#print axioms QuantumLearning.Receiver.Decision.Sky.sizeVirgo
#print axioms QuantumLearning.Receiver.Decision.Sky.contrast
