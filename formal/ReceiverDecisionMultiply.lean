import ReceiverDecisionConfiguration

/-!
# Symmetric multiplication by the tidal interaction on square-integrable states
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

def Geometry.observable (E : ℂ) : Lp H 2 ν →ₗ[ℂ] Lp H 2 ν where
  toFun := g.act E
  map_add' u v := by
    apply Lp.ext
    filter_upwards [g.act_apply E (u+v),Lp.coeFn_add u v,
      Lp.coeFn_add (g.act E u) (g.act E v),g.act_apply E u,g.act_apply E v]
      with i ha hb hc hd he
    rw [ha,hb,hc,Pi.add_apply,Pi.add_apply,hd,he,smul_add]
  map_smul' c v := by
    apply Lp.ext
    change g.act E (c • v) =ᵐ[ν] ⇑(c • g.act E v)
    filter_upwards [g.act_apply E (c • v),Lp.coeFn_smul c v,
      Lp.coeFn_smul c (g.act E v),g.act_apply E v] with i ha hb hc hd
    rw [ha,hb,hc,Pi.smul_apply,Pi.smul_apply,hd,smul_comm]

theorem Geometry.symmetric (E : ℂ) :
    (g.observable (H:=H) E).IsSymmetric := by
  intro u v
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [g.act_apply E u,g.act_apply E v] with i hu hv
  change ⟪g.act E u i,v i⟫_ℂ = ⟪u i,g.act E v i⟫_ℂ
  rw [hu,hv,inner_smul_left,inner_smul_right,Geometry.price,Complex.conj_ofReal]

theorem Geometry.bounded (E : ℂ) (v : Lp H 2 ν) :
    ‖g.observable E v‖ ≤ g.scale E * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [g.act_apply E v,g.scalar_bound E] with i ha hb
  change ‖g.act E v i‖ ≤ _
  rw [ha,norm_smul]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

end QuantumLearning.Receiver.Decision.Confined

#print axioms QuantumLearning.Receiver.Decision.Confined.Geometry.symmetric
#print axioms QuantumLearning.Receiver.Decision.Confined.Geometry.bounded

