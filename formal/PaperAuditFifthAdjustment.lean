import PaperAuditFifthPrice

/-!
# A midpoint estimate after phase adjustment
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {p : ℝ} {c d e : ℂ}

def Adjusted (p : ℝ) (c d : ℂ) : Prop := p * ‖1 - c‖ ≤ 2 * ‖d‖

theorem price_pos {T : ℝ} (ht : 0 < T) (hu : T ≤ 1) : 0 < price T :=
  mul_pos (by positivity) (by nlinarith)

theorem price_small {T : ℝ} (ht : 0 ≤ T) (hu : T ≤ 1) : price T ≤ 7/5 := by
  have hs : 0 ≤ (1 - T) * (17 - T - T ^ 2) := mul_nonneg (by linarith) (by nlinarith)
  unfold price
  linarith only [hs]

theorem move_left {z : ℂ} (hc : 0 ≤ z.re) {r : ℝ} (hr : 0 ≤ r) :
    ‖z‖ ≤ ‖z + (r : ℂ)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  simp
  nlinarith

/-- At a maximizing phase the midpoint has to be close to one. -/
theorem adjusted_of_real (hp : 0 < p) (hc : ‖c‖ ≤ 1) (he : ‖e‖ = 1)
    {q : ℝ} (hq : p ≤ q) (ha : (p : ℂ) * c + e * (2 * d) = q) :
    Adjusted p c d := by
  have h : 0 ≤ ((p : ℂ) * (1 - c)).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re, Complex.one_re]
    exact mul_nonneg hp.le (sub_nonneg.mpr ((Complex.re_le_norm _).trans hc))
  have hm := move_left h (sub_nonneg.mpr hq)
  rw [show (p : ℂ) * (1 - c) + ((q - p : ℝ) : ℂ) = e * (2 * d) by
    rw [Complex.ofReal_sub, ← ha]; ring, norm_mul, Complex.norm_of_nonneg hp.le,
    norm_mul, he, one_mul, norm_mul, Complex.norm_ofNat] at hm
  exact hm

theorem energy_credit (hp : 0 < p) (h : Pair c d) (ha : Adjusted p c d) :
    2 * p^2 * (1 - c.re) ≤ (4 + p^2) * (1 - ‖c‖^2) := by
  have he : ‖1 - c‖ ^ 2 = 1 + ‖c‖ ^ 2 - 2 * c.re := by
    simp [Complex.sq_norm, Complex.normSq_sub]
  unfold Adjusted at ha
  have hs := pow_le_pow_left₀ (by positivity) ha 2
  rw [mul_pow, he] at hs
  linarith only [hs,h.energy]

#print axioms price_pos
#print axioms price_small
#print axioms move_left
#print axioms adjusted_of_real
#print axioms energy_credit
end QuantumLearning.Fifth
