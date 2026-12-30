import DustUniformAngle

/-!
# The gains and losses are both of first order over the entire parameter band
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

open scoped Real

variable (o : Orbit) (ho : o.Band)

theorem sector_limits :
    let p := window o ho
    32308/10^40 < p.magnitude/(2*π) ∧ p.magnitude/(2*π) < 24168/10^39 := by
  intro p
  have hp : 0 < 2*π := by positivity
  have hl : 203/10^37 ≤ p.magnitude := floor_shear o ho
  have hh : p.ξ ≤ 3037/10^37 := ceiling_size o ho
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor
  · linarith only [hl,Real.pi_lt_d20]
  · linarith only [p.mag_bound.2,hh,Real.pi_gt_d20]

theorem band_exchange {r : ℝ} (hr : 0 < r) :
    let p := window o ho
    323/10^38 < p.missed r ∧ p.missed r < p.newly r ∧ p.newly r < 2417/10^38 := by
  intro p
  have hs : p.ξ ≤ 3037/10^37 := ceiling_size o ho
  have ht := pow_le_pow_left₀ p.nonneg hs 2
  obtain ⟨ha,hb⟩ := abs_le.mp (p.angular_bound hr)
  have ha' : 32308/10^40 < p.magnitude/(2*π) := (sector_limits o ho).1
  have hb' : p.magnitude/(2*π) < 24168/10^39 := (sector_limits o ho).2
  have hn : 6208/10^74 < p.newly r - p.missed r ∧ p.newly r - p.missed r < 38431/10^73 :=
    band_net o ho hr
  refine ⟨?_,?_,?_⟩ <;> linarith only [hn.1,hn.2,ha,hb,ha',hb',ht]

end QuantumLearning.Receiver.Grain.Uniform

#print axioms QuantumLearning.Receiver.Grain.Uniform.sector_limits
#print axioms QuantumLearning.Receiver.Grain.Uniform.band_exchange

