import PaperAuditNineCubic

/-!
# The simultaneous price for one nominal column
-/

noncomputable section
namespace QuantumLearning.Nine

open Finset WordContour

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {l x p t b r β T κ : ℝ}

lemma column {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hp : 0 ≤ p) (hx : x^2 ≤ 1) (hr : 0 ≤ r)
    (hT : 0 < T) (hb : |b| ≤ t*Real.sqrt (p*(1-x^2)))
    (h : T*(u⁻¹-1)^2*(1-x^2)+β*(1-u) ≤ κ*x^2) :
    2*r*(b-u⁻¹*b)+β*p*(1-u) ≤ r^2/T*t^2 + κ*p*x^2 := by
  have he : 0 ≤ u⁻¹-1 := sub_nonneg.mpr ((one_le_inv₀ hu).mpr hu')
  have h₀ : 0 ≤ p*(1-x^2) := mul_nonneg hp (sub_nonneg.mpr hx)
  let a := Real.sqrt (p*(1-x^2))
  have ha : a^2 = p*(1-x^2) := Real.sq_sqrt h₀
  have h₁ : b-u⁻¹*b ≤ (u⁻¹-1)*(t*a) := by
    rw [show b-u⁻¹*b = (u⁻¹-1)*(-b) by ring]
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hb) he
  have h₂ : 2*r*((u⁻¹-1)*(t*a)) ≤ r^2/T*t^2 + T*(u⁻¹-1)^2*a^2 := by
    field_simp
    linarith only [sq_nonneg (r*u*t-T*(1-u)*a)]
  rw [ha] at h₂
  linarith only [mul_le_mul_of_nonneg_left h hp, h₂,
    mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ 2*r)]

def rate (r s l d y K L : ℝ) : Prop :=
  ∀ β T κ : ℝ, 0 ≤ β → 0 < T → 0 ≤ κ → covers l β T κ →
    K + β*y ≤ r^2*(1+1/T)*s^2 + (κ-1)*d^2 + r/l*L

#print axioms column
end QuantumLearning.Nine
