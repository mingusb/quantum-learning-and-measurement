import ReceiverSkyStatic

/-!
# Uniform errors on gross and net mass relative to the captured supply
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

/-- The comparison is normalized to material that crossed in the signal
experiment. At the stated strengths even the denominator error is controlled. -/
theorem static_fractions (C : ℂ) {T : ℝ} (ht : 0 ≤ T)
    (hs : T^2*‖C‖ ≤ 1/1000) {r : ℝ} (hr : 0 < r) :
    let p := staticRun C ht (hs.trans (show (1:ℝ)/1000 ≤ 1/4 by norm_num))
    let x := T^2*‖C‖
    1/4 ≤ Grain.fraction r (withWave p r) ∧
    |causedShare p r - x/π| ≤ 15*x^2 ∧ |netShare p r - x^2/6| ≤ 17*x^3 := by
  intro p x
  let c := Grain.fraction r (withWave p r)
  let g := Grain.fraction r (gained p r)
  have hx : 0 ≤ x := mul_nonneg (sq_nonneg _) (norm_nonneg _)
  have hu : x ≤ 1/1000 := hs
  have h := static_capture C ht (hs.trans (by norm_num)) hr
  have h₀ := h.1
  have ha : |g - x/(4*π)| ≤ 7/2*x^2 := h.2.1
  have hb : |c - 1/4 - x^2/24| ≤ 4*x^3 := h.2.2
  have hu' : x^3 ≤ x^2/1000 := by
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg x)]
  obtain ⟨h1,h2⟩ := abs_le.mp hb
  have hc : 1/4 ≤ c := by linarith only [h1,hu',sq_nonneg x]
  have hd : c - 1/4 ≤ x^2/10 := by linarith only [h2,hu',sq_nonneg x]
  have he : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have hj : 0 ≤ c - 1/4 := sub_nonneg.mpr hc
  have hp : 0 ≤ x/π := div_nonneg hx Real.pi_pos.le
  have hq : x/π ≤ x :=
    div_le_self hx (by linarith only [Real.pi_gt_three])
  have hf : 0 ≤ x^3 := pow_nonneg hx _
  refine ⟨hc,?_,?_⟩
  · change |g/c - x/π| ≤ 15*x^2
    rw [abs_le, le_sub_iff_add_le, le_div_iff₀ he,sub_le_iff_le_add,div_le_iff₀ he]
    have hs₁ := mul_le_mul hd hq hp (by positivity)
    have hs₂ := mul_nonneg hj hp
    have hs₃ := mul_le_mul_of_nonneg_left hc (sq_nonneg x)
    rw [show x/(4*π) = x/π/4 by ring] at ha
    obtain ⟨a,b⟩ := abs_le.mp ha
    exact ⟨by linarith only [a,hs₁,hs₃,hu',sq_nonneg x],
           by linarith only [b,hs₂,hs₃,sq_nonneg x]⟩
  · rw [netShare,h₀]
    change |(c-1/4)/c - x^2/6| ≤ 17*x^3
    rw [abs_le,le_sub_iff_add_le,le_div_iff₀ he,sub_le_iff_le_add,div_le_iff₀ he]
    have hm := mul_le_mul_of_nonneg_right hd (sq_nonneg x)
    have hn := mul_le_mul_of_nonneg_left hu hf
    have hp' := mul_nonneg hj (sq_nonneg x)
    have hq' := mul_le_mul_of_nonneg_left hc hf
    exact ⟨by linarith only [h1,hm,hn,hq',hf],by linarith only [h2,hp',hq',hf]⟩

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.static_fractions
