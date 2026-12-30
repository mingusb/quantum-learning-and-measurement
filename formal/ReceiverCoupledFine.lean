import ReceiverCoupledCertificate

/-!
# Precision at relative waveform error one part in ten thousand
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def K (loose : Bool) (c : ℝ) (r : Row) :=
  if loose && r.n == 33 then c + r.right
  else if r.n == 46 then r.right-c
  else c-r.left

set_option maxHeartbeats 7500000
set_option exponentiation.threshold 2000

theorem fine_tag :
    ∀ r ∈ rows, Tag r (1/10000) (6560586/10^10) (K false (6560586/10^10) r) := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false]
  rintro r (rfl | rfl | rfl | rfl | rfl)
  all_goals norm_num [Tag,K,Row.left,Row.right,Row.lower,Row.upper,Row.floor,visibility]

theorem fine_test :
    Test rows (1/10000) (6560586/10^10) (466886/100000) (K false (6560586/10^10)) := by
  refine ⟨by norm_num,by norm_num,by norm_num,fine_tag,?_,?_⟩
  · norm_num [bills,bill,rows,low,K,Row.upper,Row.lower,Row.left,Row.right,visibility]
  · norm_num [prices,price,rows,Row.upper,limit,visibility]
end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.fine_tag
#print axioms QuantumLearning.Receiver.Robust.fine_test

