import ReceiverSkyErrorBall

/-!
# What 0.01 percent integrated waveform uncertainty costs in the S2 example
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open Metric Drift

/-- Errors have at most the specified fraction of the total weighted action.
Individual points can have larger deviations than in a pointwise tube. -/
def safe (m : Mask) (a : ℝ) :=
  ∃ p, 1/2 < p ∧ resilient rawS2 (nuisance m) (a*‖rawS2‖) p

theorem integrated_limit (m : Mask) {a : ℝ} (hl : 0 ≤ a) (hu : a ≤ 1) :
    safe m a ↔ a < Drift.fraction m S2.series unitAction := by
  have hp : 0 < ‖rawS2‖ := lt_trans (by norm_num) norm_range.1
  have hh := Metric.infDist_le_dist_of_mem (x:=rawS2) (s:=((nuisance m) : Set _))
    ((nuisance m).zero_mem)
  rw [dist_zero_right] at hh
  have hm := mul_le_mul_of_nonneg_right hu hp.le
  have hs : Metric.infDist rawS2 (nuisance m : Set _) + a*‖rawS2‖ ≤ π/2 :=
    by linarith only [hh,hm,norm_range.2,Real.pi_gt_three]
  rw [safe,robust_test rawS2 _ (mul_nonneg hl hp.le) hs,Drift.fraction]
  exact (lt_div_iff₀ hp).symm

/-- There is a strict change of feasibility even though each nominal
template gives an experiment strictly better than guessing. -/
theorem one_in_ten_thousand :
    safe knownOnly 0.0001 ∧ safe Drift.offset 0.0001 ∧
    ¬ safe Drift.drift 0.0001 ∧ ¬ safe S2.quadratic 0.0001 ∧
    safe Drift.drift 0.00001 ∧ safe S2.quadratic 0.0000001 := by
  have hk := Drift.ratio unit_pos (Drift.known_bracket S2.rangeFlat.1)
  have ho := Drift.ratio unit_pos S2.rangeFlat
  have hd := Drift.ratio unit_pos S2.rangeLine
  have hq := Drift.ratio unit_pos S2.rangeCurve
  norm_num [Drift.frac,Drift.places] at hk ho hd hq
  have h (m : Mask) : safe m 0.0001 ↔ 0.0001 < Drift.fraction m S2.series unitAction :=
    integrated_limit _ (by norm_num) (by norm_num)
  rw [h,h,h,h,integrated_limit Drift.drift (by norm_num : (0:ℝ) ≤ 0.00001) (by norm_num),
    integrated_limit S2.quadratic (by norm_num : (0:ℝ) ≤ 0.0000001) (by norm_num)]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [hk.1,ho.1,hd.1,hd.2,hq.1,hq.2]

theorem one_percent :
    safe Drift.offset 0.01 ∧ ¬ safe Drift.offset 0.011 := by
  have ho := Drift.ratio unit_pos S2.rangeFlat
  norm_num [Drift.frac,Drift.places] at ho
  rw [integrated_limit _ (by norm_num) (by norm_num),integrated_limit _ (by norm_num) (by norm_num)]
  constructor <;> linarith only [ho.1,ho.2]

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.integrated_limit
#print axioms QuantumLearning.Receiver.Decision.Sky.one_in_ten_thousand
#print axioms QuantumLearning.Receiver.Decision.Sky.one_percent
