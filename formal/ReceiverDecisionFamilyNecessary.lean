import ReceiverDecisionFamilyDistance

/-!
# Worst-case upper bounds without assuming the worst waveform occurs
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Family

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set E} {N : Submodule ℝ E}


theorem sin_gap (x y : ℝ) (h : x ≤ y) : Real.sin y ≤ Real.sin x + (y-x) := by
  have hb := Real.abs_sin_sub_sin_le y x
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hb
  linarith only [(le_abs_self _).trans hb]

theorem square_gap (x y : ℝ) (h : x ≤ y) :
    Real.sin y^2 ≤ Real.sin x^2 + 2*(y-x) := by
  have ha := Real.abs_sin_sub_sin_le y x
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at ha
  have hb : |Real.sin y + Real.sin x| ≤ 2 := by
    exact (abs_add_le _ _).trans (by linarith only [Real.abs_sin_le_one y,Real.abs_sin_le_one x])
  have hc := mul_le_mul ha hb (abs_nonneg _) (sub_nonneg.mpr h)
  rw [← abs_mul] at hc
  linarith only [(le_abs_self _).trans hc]

theorem calibrated_upper (hs : S.Nonempty) (hb : Small S N) (R : Sensor E Bool)
    {p : ℝ} (hp : ∀ e ∈ S, ∀ x ∈ N, p ≤ average_success R e x) :
    p ≤ (1+Real.sin (least S N))/2 := by
  have h : 2*p-1-Real.sin (least S N)+least S N ≤ least S N := by
    apply greatest hs
    intro e he
    have a := success_bound R e N (hp e he)
    rw [odds,separation,clip,min_eq_left (hb _ he)] at a
    linarith only [a,sin_gap _ _ (lower N he)]
  linarith only [h]

theorem uncalibrated_upper (hs : S.Nonempty) (hb : Small S N) {R : Sensor E Bool}
    (ha : apparatus.{u} R) {p : ℝ}
    (hp : ∀ e ∈ S, ∀ x ∈ N, p ≤ random_sign R e x) :
    p ≤ (1+Real.sin (least S N)^2)/2 := by
  have h : (2*p-1-Real.sin (least S N)^2)/2+least S N ≤ least S N := by
    apply greatest hs
    intro e he
    have a := random_upper ha (hp e he)
    rw [signOdds,separation,clip,min_eq_left (hb _ he)] at a
    linarith only [a,square_gap _ _ (lower N he)]
  linarith only [h]

end QuantumLearning.Receiver.Decision.Family

#print axioms QuantumLearning.Receiver.Decision.Family.sin_gap
#print axioms QuantumLearning.Receiver.Decision.Family.square_gap
#print axioms QuantumLearning.Receiver.Decision.Family.calibrated_upper
#print axioms QuantumLearning.Receiver.Decision.Family.uncalibrated_upper

