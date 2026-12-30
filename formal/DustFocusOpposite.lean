import DustFocusScalar

/-!
# Opposite tidal forcings on any symmetric background
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Focus

open Set MeasureTheory Matrix
open scoped Matrix.Norms.Operator
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

variable {T t : ℝ} {S : Mat} {K L : ℝ → Mat} (p : Path T S K)

variable {F : ℝ → Mat} (plus : Path T S (K+F)) (minus : Path T S (K-F))

theorem sum_identity (ht : 0 ≤ T) :
    (areaLog p T - areaLog plus T) + (areaLog p T - areaLog minus T) =
    (∫ s in (0:ℝ)..T, cost p plus s) + ∫ s in (0:ℝ)..T, cost p minus s := by
  have hp (s : ℝ) : tested p (fun u => (K+F) u - K u) s = tested p F s := by
    simp [tested]
  have hn (s : ℝ) : tested p (fun u => (K-F) u - K u) s = -tested p F s := by
    simp [tested]
  rw [log_difference p plus ht,log_difference p minus ht,funext hp,funext hn,
    intervalIntegral.integral_neg]
  ring

theorem sign_gap (ht : 0 < T) (hn : ∃ s ∈ Icc 0 T, F s ≠ 0) :
    (plus.J T).det * (minus.J T).det < (p.J T).det ^ 2 := by
  obtain ⟨s,hs,hf⟩ := hn
  have a := cost_positive p plus ht ⟨s,hs,by simpa using hf⟩
  have b := cost_positive p minus ht ⟨s,hs,by simpa using hf⟩
  have e := sum_identity p plus minus ht.le
  have h := right_mem_Icc.mpr ht.le
  have hp := p.regular _ h
  have hu := plus.regular _ h
  have hv := minus.regular _ h
  rw [sq,← Real.log_lt_log_iff (mul_pos hu hv) (mul_pos hp hp),
    Real.log_mul hu.ne' hv.ne',Real.log_mul hp.ne' hp.ne']
  unfold areaLog at e
  linarith only [e,a,b]

theorem each_sign (ht : 0 < T) (hn : ∃ s ∈ Icc 0 T, F s ≠ 0)
    (hi : Isotropic p) (hz : ∀ s ∈ Icc 0 T, trace (F s) = 0) :
    (plus.J T).det < (p.J T).det ∧ (minus.J T).det < (p.J T).det := by
  obtain ⟨s,hs,hf⟩ := hn
  constructor
  · exact smaller p plus ht hi ⟨s,hs,by simpa using hf⟩ (by
      intro u hu; simp [hz u hu])
  · exact smaller p minus ht hi ⟨s,hs,by simpa using hf⟩ (by
      intro u hu; simp [hz u hu])

end QuantumLearning.Receiver.Grain.Focus

#print axioms QuantumLearning.Receiver.Grain.Focus.sum_identity
#print axioms QuantumLearning.Receiver.Grain.Focus.sign_gap
#print axioms QuantumLearning.Receiver.Grain.Focus.each_sign

