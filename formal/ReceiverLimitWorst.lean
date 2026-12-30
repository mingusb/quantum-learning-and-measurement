import ReceiverLimitPrecision

/-!
# Worst precision of one fixed setting against a refitted final readout
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

variable {δ c γ u : ℝ} {w : Fit} {F : Row → ℝ}

theorem example_allowed (hd : 0 ≤ δ) : Allowed δ (applied δ parts) := by
  obtain ⟨he,ho,hp⟩ := example_legal hd
  exact ⟨parts_plan _,by rwa [flat_field,parts_flat],by rwa [flat_field,parts_flat],
    by rwa [flat_field,parts_flat]⟩

theorem worst_range (ht : Test rows δ c γ F) (hu : CeilingTest δ u)
    (hd : δ ≤ 1/1000) (hw : Window storeFit.center storedRadius w)
    (he : best Stored location = planValue w selected) :
    γ ≤ worst w δ ∧ worst w δ < u := by
  let gs := applied δ parts
  have hg : Allowed δ gs := example_allowed ht.error
  have hm : relative w (0,0) gs ∈ ratios w δ := ⟨gs,(0,0),hg,rfl⟩
  have hl : ∀ y ∈ ratios w δ, γ ≤ y := by
    rintro _ ⟨g,q,h,rfl⟩
    exact (ht.relative_bound hd hw h q).le
  refine ⟨le_csInf ⟨_,hm⟩ hl,lt_of_le_of_lt (csInf_le ⟨γ,hl⟩ hm) ?_⟩
  rw [relative,div_lt_iff₀ (hg.positive hd w _),← mul_assoc]
  unfold gs
  rw [flat_field,parts_flat]
  exact hu.example hw he (ht.signal hw hg)

theorem worst_gain :
    ∃ w, Inside storeFit.center storedRadius w ∧
      (∀ v, planValue w selected ≤ planValue v selected) ∧
      best Stored location = planValue w selected ∧
      466886/100000 ≤ worst w (1/10000) ∧ worst w (1/10000) < 466949/100000 ∧
      40189/10000 ≤ worst w (1/1000) ∧ worst w (1/1000) < 40815/10000 := by
  obtain ⟨w,hw,hm,_,_,_,_,he⟩ := stored_exact
  have ht := worst_range fine_test fine_ceiling (by norm_num) hw.closed he
  exact ⟨w,hw,hm,he,ht.1,ht.2,worst_range wide_test wide_ceiling le_rfl hw.closed he⟩

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.example_allowed
#print axioms QuantumLearning.Receiver.Robust.worst_range
#print axioms QuantumLearning.Receiver.Robust.worst_gain

