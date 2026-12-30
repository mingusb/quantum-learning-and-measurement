import ReceiverDecisionMultiply

/-!
# Operator norm on the joint configuration and auxiliary space
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open MeasureTheory
open scoped InnerProductSpace

variable {Ω H : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (g : Geometry ν)

theorem Geometry.signal_bound (E F : ℂ) (v : Lp H 2 ν) :
    ‖g.observable E v - g.observable F v‖ ≤ g.scale (E-F) * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (g.act E v) (g.act F v),g.act_apply E v,
    g.act_apply F v,g.support] with i hd he hf hx
  change ‖(g.act E v - g.act F v : Lp H 2 ν) i‖ ≤ _
  rw [hd,Pi.sub_apply,he,hf,← sub_smul,norm_smul,Geometry.price,Geometry.price,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (energy_limit g.mass_nonneg hx E F) (norm_nonneg _)

def Geometry.operator (E : ℂ) : Lp H 2 ν →L[ℂ] Lp H 2 ν :=
  (g.observable E).mkContinuous (g.scale E) (g.bounded E)

theorem Geometry.op_bound (E F : ℂ) :
    ‖g.operator (H:=H) E - g.operator (H:=H) F‖ ≤ g.μ*g.b^2/2 * ‖E-F‖ := by
  have hm := g.mass_nonneg
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (g.signal_bound E F)

theorem Geometry.frequency_bound (E F : ℂ) {hbar : ℝ} (hp : 0 < hbar)
    (v : Lp H 2 ν) (hv : ‖v‖ = 1) :
    ‖((hbar⁻¹:ℝ):ℂ) • g.observable E v - ((hbar⁻¹:ℝ):ℂ) • g.observable F v‖ ≤
      g.μ*g.b^2/(2*hbar)*‖E-F‖ := by
  rw [← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  apply (mul_le_mul_of_nonneg_left (g.signal_bound E F v) (inv_pos.mpr hp).le).trans_eq
  rw [hv,Geometry.scale]
  ring

end QuantumLearning.Receiver.Decision.Confined

#print axioms QuantumLearning.Receiver.Decision.Confined.Geometry.signal_bound
#print axioms QuantumLearning.Receiver.Decision.Confined.Geometry.op_bound
#print axioms QuantumLearning.Receiver.Decision.Confined.Geometry.frequency_bound

