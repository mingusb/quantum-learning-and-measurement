import RetryFaults

/-! # A half-percent reserve at one million devices -/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1040000

lemma admissible242 : w 242 < x := by norm_num [w,denom,x_exact]

lemma box242 : 94870/10000000 < rate 242 ∧ rate 242 < 94871/10000000 := by
  apply rate_box _ _ _ admissible242 <;> norm_num [x_exact,w,denom]

theorem robust242 : errorCap 242 < 608/10000000 ∧ retryCap 242 < 95/10000 := by
  unfold errorCap retryCap cleanError denom noise
  obtain ⟨lo,hi⟩ := box242
  constructor <;> linarith

theorem half_percent (F : Faults) :
    (device 242 admissible242 F).errors < 608/10000000 ∧
    (device 242 admissible242 F).retries < 95/10000 :=
  ⟨(device_bounds admissible242 F).1.trans_lt robust242.1,
    (device_bounds admissible242 F).2.trans_lt robust242.2⟩

end QuantumLearning.GateTetra.Retry

#print axioms QuantumLearning.GateTetra.Retry.robust242
#print axioms QuantumLearning.GateTetra.Retry.half_percent
