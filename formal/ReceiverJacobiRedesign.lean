import ReceiverJacobiBest

/-!
# The gain and cost of keeping the nominal controls
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust.Jacobi

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000


theorem retention_numbers :
    0 < fiveBound ∧
    9999991075/10^10 * (cap:ℝ) < infoLo ∧
    infoHi < 9999991097/10^10 * fiveBound := by
  norm_num [infoLo,infoHi,gainLo,gainHi,top,low,lowScale,highScale,
    fiveBound,fiveDot,fiveCost,cap]

theorem single_numbers :
    0 < oneBound ∧
    648280118/10^8 * (capEnd:ℝ) < infoLo ∧
    infoHi < 648280121/10^8 * oneBound := by
  norm_num [infoLo,infoHi,gainLo,gainHi,top,low,lowScale,highScale,
    oneBound,oneDot,oneCost,capEnd]

theorem retention {w : Fit} (hw : optimal w) :
    9999991075/10^10 < info w / unrestricted ∧ info w / unrestricted < 9999991097/10^10 := by
  obtain ⟨a,b⟩ := free_bracket
  obtain ⟨p,c,d⟩ := retention_numbers
  obtain ⟨e,f⟩ := info_bounds hw
  rw [lt_div_iff₀ (p.trans_le a),div_lt_iff₀ (p.trans_le a)]
  constructor
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left b (by norm_num)) (c.trans_le e)
  · exact lt_of_lt_of_le (f.trans_lt d) (mul_le_mul_of_nonneg_left a (by norm_num))

theorem improvement {w : Fit} (hw : optimal w) :
    648280118/10^8 < info w / oneRead ∧ info w / oneRead < 648280121/10^8 := by
  obtain ⟨a,b⟩ := last_bracket
  obtain ⟨p,c,d⟩ := single_numbers
  obtain ⟨e,f⟩ := info_bounds hw
  rw [lt_div_iff₀ (p.trans_le a),div_lt_iff₀ (p.trans_le a)]
  constructor
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left b (by norm_num)) (c.trans_le e)
  · exact lt_of_lt_of_le (f.trans_lt d) (mul_le_mul_of_nonneg_left a (by norm_num))

theorem change_of_source :
    ∃ w f s, optimal w ∧ Survey (prescribed w) common source f s ∧
      Report actual f s ∧ Selective f 1 ∧ (∀ d, f d 0 = 0) ∧ 0 < s ∧
      8903/10^4 < 10^6*(1-(1/s)/unrestricted) ∧
      10^6*(1-(1/s)/unrestricted) < 8925/10^4 ∧
      648280118/10^8 < (1/s) / oneRead ∧ (1/s) / oneRead < 648280121/10^8 := by
  obtain ⟨w,hw⟩ := choose_fit
  obtain ⟨f,s,h,hs,hz,hp,hi⟩ := calibrated_report hw
  refine ⟨w,f,s,hw,h,report h,hs,hz,hp,?_⟩
  rw [hi]
  obtain ⟨a,b⟩ := retention hw
  refine ⟨?_,?_,improvement hw⟩ <;> linarith only [a,b]

end QuantumLearning.Receiver.Robust.Jacobi

#print axioms QuantumLearning.Receiver.Robust.Jacobi.retention_numbers
#print axioms QuantumLearning.Receiver.Robust.Jacobi.single_numbers
#print axioms QuantumLearning.Receiver.Robust.Jacobi.retention
#print axioms QuantumLearning.Receiver.Robust.Jacobi.improvement
#print axioms QuantumLearning.Receiver.Robust.Jacobi.change_of_source

