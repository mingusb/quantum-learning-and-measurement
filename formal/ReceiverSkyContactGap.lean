import ReceiverSkyContactTimes

/-!
# How the endpoint contact count differs from contact during the exposure
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open MeasureTheory
open QuantumLearning.Receiver.Grain.Uniform

variable (p : Uniform.Run) {r : ℝ}

lemma union_counts (hr : 0 < r) :
    Grain.fraction r (reference r) + p.newly r ≤ Grain.fraction r (anyContact p r) := by
  have h : reference r ∪ (p.meets r \ reference r) ⊆ anyContact p r := by
    intro z hz
    rcases hz with h|h
    · refine ⟨reference_inside hr h,0,left_mem_Icc.mpr p.ok.duration,?_⟩
      rw [(p.motion z).2.1]
      exact reference_member.mp h
    exact ⟨p.enclosed r h.1,p.T,p.last_time,p.meets_member.mp h.1⟩
  have ha := fraction_mono h (fun _ hx => hx.1)
  have hm : MeasurableSet (reference r) := measurableSet_closedBall
  have hb := measureReal_union (μ:=volume) disjoint_sdiff_right ((p.meets_meas r).diff hm)
    (disk_finite (reference_inside hr)) (disk_finite (sdiff_subset.trans (p.enclosed r)))
  rw [Grain.fraction,hb,add_div] at ha
  exact ha

/-- On the circular model the gain from counting at any time exceeds the net
endpoint gain by at least the entire mass of the pairs that left the disk. -/
theorem contact_gap (last phase : ℝ) (hr : 0 < r) :
    let P := Uniform.experiment last phase
    let during := Grain.fraction r (anyContact P r)
    let final := Grain.fraction r (P.meets r)
    MeasurableSet (anyContact P r) ∧
      323/10^38 < during - final ∧
      0 < final - 1/4 ∧
      84*10^31*(final-1/4) < during-1/4 := by
  intro P d f
  obtain ⟨_,_,_,_,_,_,_,h₀,h₁,_,_,h₂,h₃,h₄⟩ := Uniform.epoch_contacts last phase hr
  have h : 1/4 + P.newly r ≤ d := by
    rw [← h₀]
    exact union_counts P hr
  have he : P.newly r - P.missed r = f - 1/4 := h₂
  have hf : 323/10^38 < P.missed r := h₁
  have hp : 6208/10^74 < f-1/4 ∧ f-1/4 < 38431/10^73 := by
    rw [← he]
    exact ⟨h₃,h₄⟩
  have hg : 323/10^38 < d-f := by linarith only [h,he,hf]
  refine ⟨(anyContact_compact P r).isClosed.measurableSet,hg,?_,?_⟩
  · exact (by norm_num : (0:ℝ) < 6208/10^74).trans hp.1
  linarith only [hg,hp.1,hp.2]

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.union_counts
#print axioms QuantumLearning.Receiver.Decision.Sky.contact_gap
