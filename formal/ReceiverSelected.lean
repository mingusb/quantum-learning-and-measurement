import ReceiverDominance

/-!
# The support of the selected timing at every real fit
-/

noncomputable section
namespace QuantumLearning.Receiver

def selected := planGroups fiveTiming.batches

set_option maxRecDepth 9000
set_option maxHeartbeats 2000000

theorem selected_inputs : selected.flatten = template := by decide +kernel
theorem selected_lengths : selected.map List.length = [46,38,33,37,46] := by decide +kernel

theorem Five.identified {f : Direction → ℝ → ℝ} {s : ℝ} (h : Five f s) :
    Timed (99/100) selected f s := by
  obtain ⟨gs,hf,hl,ha⟩ := h
  rwa [same_groups (hf.trans selected_inputs.symm) (hl.trans selected_lengths.symm)] at ha

theorem selected_proper : Proper selected := by
  obtain ⟨_,_,h,_⟩ := fixed_five.lower
  exact (Five.identified h).proper

theorem selected_at_fit : planValue location.center selected ≤ upper := by
  have hu := plan_upper selected_proper selected_inputs.symm every_interval
  rw [endpoint] at hu
  simpa [origin] using hu

theorem selected_lower (w : Fit) :
    precisionAt fiveLow units16 ≤ planValue w selected := by
  obtain ⟨f,s,hf,hs,hz,hp,hl⟩ := fixed_five.lower
  obtain ⟨_,a,hd,hb⟩ := (Five.identified hf).directional w
  have he : a = 1 := by simpa [probe] using hd.unique (hs (probe w))
  rw [he,one_pow,hz,zero_pow (by decide : 2 ≠ 0),sub_zero,mul_comm] at hb
  exact hl.trans ((div_le_iff₀ hp).mpr hb)

theorem selected_pos (w : Fit) : 0 < planValue w selected :=
  (precisionAt_pos (by decide) units16_pos).trans_le (selected_lower w)

theorem uniform_upper (w : Fit)
    (hm : ∀ gs, Proper gs → gs.flatten = template → gs ≠ selected →
      planValue w gs ≤ planValue w selected) :
    Ceiling Stored location (planValue w selected) := by
  intro f s h hc
  obtain ⟨gs,hg,ht,hd⟩ := h.path w
  have he : planValue w gs ≤ planValue w selected := by
    by_cases h1 : gs = selected
    · exact h1 ▸ le_rfl
    · exact hm gs hg ht h1
  obtain ⟨_,a,ha,hb⟩ := hd.weaken he
  have hx : a = 1 := by simpa [probe] using ha.unique (hc (probe w))
  rwa [hx,one_pow,h.nominal (probe w) (residual location)] at hb

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.selected_inputs
#print axioms QuantumLearning.Receiver.selected_lengths
#print axioms QuantumLearning.Receiver.Five.identified
#print axioms QuantumLearning.Receiver.selected_proper
#print axioms QuantumLearning.Receiver.selected_at_fit
#print axioms QuantumLearning.Receiver.selected_lower
#print axioms QuantumLearning.Receiver.selected_pos
#print axioms QuantumLearning.Receiver.uniform_upper

