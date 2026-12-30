import DustAngleIntegral

/-!
# Both contact probabilities and the positive difference between them
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
open scoped Real

def fmin : ℝ := 2158927182901777653/10^53
def fmax : ℝ := 2158927182901777654/10^53

theorem angular_digits :
    fmin + 2/10^63 < magnitude/(2*π) ∧ magnitude/(2*π) < fmax - 2/10^63 := by
  have hp : 0 < 2*π := by positivity
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  unfold fmin fmax magnitude
  constructor
  · linarith only [shear_magnitude.1,Real.pi_lt_d20]
  · linarith only [shear_magnitude.2,Real.pi_gt_d20]

theorem change_intervals {r : ℝ} (hr : 0 < r) :
    fmin < newly r ∧ newly r < fmax ∧ fmin < missed r ∧ missed r < fmax := by
  obtain ⟨l,h⟩ := angular_digits
  obtain ⟨a,b⟩ := abs_le.mp (angular_bound hr)
  obtain ⟨_,_,_,_,c,d⟩ := contacts hr
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [l,h,a,b,c,d]

theorem impact_result {r : ℝ} (hr : 0 < r) :
    fraction r (reference r) = 1/4 ∧
    2158927182901777653/10^53 < missed r ∧ missed r < newly r ∧
    newly r < 2158927182901777654/10^53 ∧
    newly r - missed r = fraction r (meets r) - 1/4 ∧
    307093426926778584899695912/10^95 < newly r - missed r ∧
    newly r - missed r < 307093426926778584899695913/10^95 := by
  obtain ⟨h0,_,_,he,hl,hu⟩ := contacts hr
  obtain ⟨_,hn,hm,_⟩ := change_intervals hr
  exact ⟨h0,hm,by linarith only [hl],hn,he,hl,hu⟩

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.angular_digits
#print axioms QuantumLearning.Receiver.Grain.change_intervals
#print axioms QuantumLearning.Receiver.Grain.impact_result

