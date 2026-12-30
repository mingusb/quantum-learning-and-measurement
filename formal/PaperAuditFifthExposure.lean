import PaperAuditFifthVisibility

/-!
# An explicit one-qubit exposure for every feasible price
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {ι : Type} [Fintype ι] {c d : ι → ℂ} {T : ℝ}

def exposure (T : ℝ) (c d : ι → ℂ) :=
  price T * portion (loss c) / 2 / ‖∑ i, d i‖

theorem exposure_ok (ht : 0 < T) (ht' : T ≤ 1) (h : ∀ i, Pair (c i) (d i))
    (hs : price T * (7/16 + loss c) ≤ 2 * ‖∑ i, d i‖) :
    0 < exposure T c d ∧ exposure T c d ≤ 1 - portion (loss c) ∧
    ‖((exposure T c d : ℝ) : ℂ) * ∑ i, d i‖ = price T * portion (loss c) / 2 := by
  have hy := loss_nonneg h
  have hp := price_pos ht ht'
  have hd : 0 < ‖∑ i, d i‖ := by
    linarith only [hs, show 0 < price T * (7/16 + loss c) by positivity]
  obtain ⟨h₀,h₁⟩ := range_portion hy
  have hv : 0 < portion (loss c) := by linarith
  have hu : 0 < exposure T c d := by unfold exposure; positivity
  refine ⟨hu,?_,?_⟩
  · rw [exposure, div_le_iff₀ hd]
    have he : portion (loss c) = (1 - portion (loss c)) * (7/16 + loss c) := by
      unfold portion
      field_simp
      ring
    conv_lhs => rw [he]
    linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h₁.le)]
  · rw [norm_arg hu.le, exposure, div_mul_cancel₀ _ hd.ne']

theorem gap_fifth (ht : 0 < T) (ht' : T ≤ 1)
    (h : ∀ i, Pair (c i) (d i)) (ha : ∀ i, Adjusted (price T) (c i) (d i))
    (hs : price T * (7/16 + loss c) ≤ 2 * ‖∑ i, d i‖) :
    T/5 ≤ gap (exposure T c d) c d := by
  obtain ⟨hu,hw,he⟩ := exposure_ok ht ht' h hs
  obtain ⟨hv,hv'⟩ := range_portion (loss_nonneg h)
  have hb := vis_bound ht ht' hv hv'.le
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at hb
  have hl := sinh_lower ((exposure T c d : ℂ) * ∑ i, d i)
  rw [he] at hl
  rw [gap_eq h, le_div_iff₀ (totalN_pos h _)]
  exact (mul_le_mul_of_nonneg_left (product_discount ht ht' h ha hu hw)
    (by positivity : 0 ≤ T/5)).trans (hb.trans hl)

#print axioms exposure_ok
#print axioms gap_fifth
end QuantumLearning.Fifth
