import ReceiverDecisionFamilyNecessary

/-!
# A projection with constant null probability and a lower bound throughout an interval
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Family

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


def rotate (a : ℝ) : Readout Bool where
  a i := if i then Real.sin a else Real.cos a
  b i := if i then Real.cos a else -Real.sin a
  c _ := 0
  d _ := 0
  complete x y := by
    rw [Fintype.sum_bool]
    simp only [intensity,Bool.false_eq_true,ite_true,ite_false]
    linear_combination (x^2+y^2) * Real.sin_sq_add_cos_sq a

def tilted (r : ℝ) := rotate (π/4-r/2)

theorem positive_probability (a t : ℝ) : prob (rotate a) t true = Real.sin (a+t)^2 := by
  simp [prob,rotate,intensity,Real.sin_add]

theorem null (r : ℝ) : prob (tilted r) 0 false = (1+Real.sin r)/2 := by
  have h := Real.cos_two_mul (π/4-r/2)
  rw [show 2*(π/4-r/2)=π/2-r by ring,Real.cos_pi_div_two_sub] at h
  simp [tilted,prob,rotate,intensity]
  linarith only [h]

theorem rise {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π/2) :
    Real.sin a^2 ≤ Real.sin b^2 := by
  have h := Real.strictMonoOn_sin.monotoneOn
    (show a ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [Real.pi_pos],hab.trans hb⟩)
    (show b ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [Real.pi_pos],hb⟩) hab
  exact pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi ha
    (by linarith only [hab,hb,Real.pi_pos])) h _

theorem window {a t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t) (hu : t ≤ π-a) :
    Real.sin a^2 ≤ Real.sin t^2 := by
  rcases le_or_gt t (π/2) with h|h
  · exact rise ha ht h
  · rw [← Real.sin_pi_sub t]
    exact rise ha (by linarith only [hu]) (by linarith only [h])

theorem hit {r t : ℝ} (hr : 0 ≤ r) (ht : r ≤ t) (hu : t ≤ π/2) :
    (1+Real.sin r)/2 ≤ prob (tilted r) t true := by
  rw [tilted,positive_probability]
  have h := window (a:=π/4+r/2) (t:=π/4-r/2+t)
    (by linarith only [hr,Real.pi_pos]) (by linarith only [ht]) (by linarith only [hu])
  rw [show π/4+r/2 = π/2-(π/4-r/2) by ring,Real.sin_pi_div_two_sub] at h
  have he : Real.cos (π/4-r/2)^2 = (1+Real.sin r)/2 := by
    simpa [tilted,prob,rotate,intensity] using null r
  exact he.symm.le.trans h

end QuantumLearning.Receiver.Decision.Family

#print axioms QuantumLearning.Receiver.Decision.Family.positive_probability
#print axioms QuantumLearning.Receiver.Decision.Family.null
#print axioms QuantumLearning.Receiver.Decision.Family.rise
#print axioms QuantumLearning.Receiver.Decision.Family.window
#print axioms QuantumLearning.Receiver.Decision.Family.hit

