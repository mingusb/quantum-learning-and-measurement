import ReceiverRefine

/-!
# Uniform exclusion at the high-precision fit
-/

noncomputable section
namespace QuantumLearning.Receiver

set_option maxRecDepth 9000
set_option maxHeartbeats 1800000

theorem value_at_store : planValue storeFit.center selected ≤ storeCeiling := by
  have hu := plan_upper selected_proper (store_input.trans selected_inputs.symm) store_all
  rw [store_end] at hu
  simpa [origin] using hu

theorem alternate_focus {gs : List (List Panel)} (h : Proper gs)
    (ht : gs.flatten = template) (hh : gs.map List.length ≠ [46,38,33,37,46]) :
    planValue storeFit.center gs ≤ (focusCeiling:ℝ) := by
  have hu := detour_upper h (focus_input.trans ht.symm) focus_all focus_named
    (by rfl) (by rwa [focus_lengths])
  rw [focus_end,Nat.cast_add] at hu
  exact le_of_add_le_add_left hu

theorem refined_gap :
    inflate storedWeight focusCeiling (200*(12*(storedRadius:ℝ))) < precisionAt fiveLow units16 :=
  envelope_lt (by decide) units16_pos (by decide +kernel)

theorem refined_exclusion {w : Fit} (h : Window storeFit.center storedRadius w)
    {gs : List (List Panel)} (hg : Proper gs) (ht : gs.flatten = template) (hne : gs ≠ selected) :
    planValue w gs < planValue w selected := by
  have he : gs.map List.length ≠ [46,38,33,37,46] := fun hlen =>
    hne (same_groups (ht.trans selected_inputs.symm) (hlen.trans selected_lengths.symm))
  have hu := alternate_focus hg ht he
  have hd := plan_drift h stored_weight_pos gs
  rw [ht,template_size,Nat.cast_ofNat] at hd
  exact lt_of_le_of_lt (hd.trans (price_increase stored_weight_pos hu))
    (refined_gap.trans_le (selected_lower w))

theorem refined_ceiling {w : Fit} (h : Window storeFit.center storedRadius w) :
    Ceiling Stored location (planValue w selected) :=
  uniform_upper w (fun _ hg ht hn => (refined_exclusion h hg ht hn).le)


end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.value_at_store
#print axioms QuantumLearning.Receiver.alternate_focus
#print axioms QuantumLearning.Receiver.refined_gap
#print axioms QuantumLearning.Receiver.refined_exclusion
#print axioms QuantumLearning.Receiver.refined_ceiling

