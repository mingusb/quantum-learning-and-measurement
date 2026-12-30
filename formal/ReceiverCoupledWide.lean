import ReceiverCoupledFine

/-!
# Precision at relative waveform error one part in one thousand
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

set_option maxHeartbeats 7500000
set_option exponentiation.threshold 2000

theorem wide_tag :
    ∀ r ∈ rows, Tag r (1/1000) (6086825/10^10) (K true (6086825/10^10) r) := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false]
  rintro r (rfl | rfl | rfl | rfl | rfl)
  all_goals norm_num [Tag,K,Row.left,Row.right,Row.lower,Row.upper,Row.floor,visibility]

theorem wide_test :
    Test rows (1/1000) (6086825/10^10) (40189/10000) (K true (6086825/10^10)) := by
  refine ⟨by norm_num,by norm_num,by norm_num,wide_tag,?_,?_⟩
  · norm_num [bills,bill,rows,low,K,Row.upper,Row.lower,Row.left,Row.right,visibility]
  · norm_num [prices,price,rows,Row.upper,limit,visibility]

theorem shared_error :
    ∃ w, Inside storeFit.center storedRadius w ∧
      (∀ v, planValue w selected ≤ planValue v selected) ∧
      best Stored location = planValue w selected ∧
      improves w (1/10000) (466886/100000) ∧
      improves w (1/1000) (40189/10000) := by
  obtain ⟨w,hw,hm,_,_,_,_,he⟩ := stored_exact
  have hp := certified hw.closed
  exact ⟨w,hw,hm,he,fine_test.guarantee hw.closed hm hp,wide_test.guarantee hw.closed hm hp⟩

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.wide_tag
#print axioms QuantumLearning.Receiver.Robust.wide_test
#print axioms QuantumLearning.Receiver.Robust.shared_error

