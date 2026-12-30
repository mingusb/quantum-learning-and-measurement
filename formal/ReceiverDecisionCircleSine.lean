import ReceiverDecisionSignEarth
import DustSolar

/-!
# Angular inputs for a phase-independent receiver
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

open QuantumLearning.Receiver.Grain

theorem sine_box {x a b l u : ℝ} (hl : 0 ≤ a) (hu : b ≤ 1)
    (ha : a ≤ x) (hb : x ≤ b) (hc : l ≤ a-b^3/6-b^5/100)
    (hd : b-a^3/6+b^5/100 ≤ u) : l ≤ Real.sin x ∧ Real.sin x ≤ u := by
  have hx := hl.trans ha
  have h := Real.sin_bound (x:=x) (by rw [abs_of_nonneg hx]; exact hb.trans hu)
  rw [abs_of_nonneg hx] at h
  obtain ⟨h1,h2⟩ := abs_le.mp h
  have hh := pow_le_pow_left₀ hx hb 5
  exact ⟨by linarith only [h1,hh,ha,hc,pow_le_pow_left₀ hx hb 3],
    by linarith only [h2,hh,hb,hd,pow_le_pow_left₀ hl ha 3]⟩

theorem inclination_range : 970365102/10^10 ≤ Real.sin (south-obliquity) ∧
    Real.sin (south-obliquity) ≤ 970366837/10^10 := by
  apply sine_box (a:=9718960284/10^11) (b:=9718960285/10^11) <;>
    norm_num [south,obliquity] <;> linarith only [Real.pi_gt_d20,Real.pi_lt_d20]

theorem southHalf_range : 2504272409/10^10 ≤ Real.sin (south/2) ∧
    Real.sin (south/2) ≤ 2504480305/10^10 := by
  apply sine_box (a:=25314120353/10^11) (b:=25314120354/10^11) <;>
    norm_num [south] <;> linarith only [Real.pi_gt_d20,Real.pi_lt_d20]

theorem tilt_range : 3975674719/10^10 ≤ Real.sin (obliquity) ∧
    Real.sin (obliquity) ≤ 3977966323/10^10 := by
  apply sine_box (a:=40909280422/10^11) (b:=40909280423/10^11) <;>
    norm_num [obliquity] <;> linarith only [Real.pi_gt_d20,Real.pi_lt_d20]

theorem nodeHalf_range : 312641915/10^10 ≤ Real.sin (offset/2) ∧
    Real.sin (offset/2) ≤ 312641922/10^10 := by
  apply sine_box (a:=3126928749/10^11) (b:=3126928750/10^11) <;>
    norm_num [offset,ascension] <;> linarith only [Real.pi_gt_d20,Real.pi_lt_d20]

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.sine_box
#print axioms QuantumLearning.Receiver.Decision.inclination_range
#print axioms QuantumLearning.Receiver.Decision.southHalf_range
#print axioms QuantumLearning.Receiver.Decision.tilt_range
#print axioms QuantumLearning.Receiver.Decision.nodeHalf_range

