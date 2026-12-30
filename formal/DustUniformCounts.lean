import DustUniformProbability
import DustCounts

/-!
# A newly counted pair arrives before or at the end of the interval
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


variable (p : Run)

def newly (r : ℝ) := fraction r (p.meets r \ reference r)
def missed (r : ℝ) := fraction r (reference r \ p.meets r)

theorem count_difference {r : ℝ} (hr : 0 < r) :
    p.newly r - p.missed r = fraction r (p.meets r) - fraction r (reference r) := by
  have hm : MeasurableSet (reference r) := measurableSet_closedBall
  rw [newly,missed,fraction_inter (p.meets_meas r) hm (p.enclosed r),
    fraction_inter hm (p.meets_meas r) (reference_inside hr),inter_comm]
  ring

theorem count_error {r : ℝ} (hr : 0 < r) :
    |p.newly r - p.missed r - energy p.E p.T/2| ≤ 4*p.ξ^3 := by
  rw [p.count_difference hr]
  exact p.change_in_fraction hr

theorem first_arrival {x : ℝ → ℂ} {r T : ℝ} (hT : 0 < T) (h : ContinuousOn x (Icc 0 T))
    (h0 : r < ‖x 0‖) (h1 : ‖x T‖ ≤ r) :
    ∃ t ∈ Ioc 0 T, ‖x t‖ = r ∧ ∀ s ∈ Ico 0 t, r < ‖x s‖ := by
  let S := {t : Icc (0:ℝ) T | ‖x t‖ = r}
  have hs : IsCompact S := (isClosed_eq h.norm.domRestrict continuous_const).isCompact
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hT.le h.norm
    (show r ∈ Icc ‖x T‖ ‖x 0‖ from ⟨h1,h0.le⟩)
  obtain ⟨τ,hτ,hmin⟩ := hs.exists_isLeast ⟨⟨t,ht⟩,he⟩
  change ‖x τ‖ = r at hτ
  have hp : 0 < τ.val := τ.property.1.lt_of_ne (fun hz => h0.ne' (hz ▸ hτ))
  have hu := τ.property.2
  refine ⟨τ.val,⟨hp,hu⟩,hτ,fun s hst => ?_⟩
  by_contra! hn
  have hc := h.norm.mono (Icc_subset_Icc_right (hst.2.le.trans hu))
  obtain ⟨u,hm,he'⟩ := intermediate_value_Icc' hst.1 hc
    (show r ∈ Icc ‖x s‖ ‖x 0‖ from ⟨hn,h0.le⟩)
  have hi : u ∈ Icc 0 T := ⟨hm.1,hm.2.trans (hst.2.le.trans hu)⟩
  exact (hm.2.trans_lt hst.2).not_ge (hmin (show (⟨u,hi⟩ : Icc (0:ℝ) T) ∈ S from he'))

theorem newly_cross {r : ℝ} {z : ℂ} (hz : z ∈ p.meets r \ reference r) :
    r < ‖z‖ ∧ ‖p.endpoint z‖ ≤ r ∧ (∃ t ∈ Ioc 0 p.T, ‖p.track z t‖ = r ∧
      ∀ s ∈ Ico 0 t, r < ‖p.track z s‖) := by
  have hi := lt_of_not_ge (fun hh => hz.2 (reference_member.mpr hh))
  have hf := p.meets_member.mp hz.1
  obtain ⟨h,hx,_⟩ := p.motion z
  have hT : 0 < p.T := by
    apply lt_of_le_of_ne p.ok.duration
    intro he
    unfold endpoint at hf
    rw [← he,hx] at hf
    exact hi.not_ge hf
  refine ⟨hi,hf,?_⟩
  exact first_arrival hT (path_continuous h) (by rwa [hx]) hf
end Run

end QuantumLearning.Receiver.Grain.Uniform

#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.count_difference
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.count_error
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.first_arrival
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.newly_cross

