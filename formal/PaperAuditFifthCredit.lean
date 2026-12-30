import PaperAuditFifthAdjustment
import PaperAuditFifthFactor

/-!
# Retaining the unused part of the square root tangent
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {c d : ℂ} {u T : ℝ}

theorem discount (ht : 0 < T) (hu : T ≤ 1) (h : Pair c d)
    (ha : Adjusted (price T) c d) :
    16/25 * T^2 * (1 - c.re) ≤ 1 - ‖c‖^2 := by
  have hp := price_pos ht hu
  have hp' := price_small ht.le hu
  have hlo : 277/200 * T ≤ price T := by
    unfold price
    linarith only [ht, mul_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.le hu (n := 2))) ht.le]
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlo 2) h.loss
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hp' 2)
    (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) h.center (n := 2)))
  linarith only [energy_credit hp h ha,h₁,h₂,mul_nonneg (sq_nonneg T) h.loss]

theorem tangent (c : ℂ) (hu : u < 1) :
    ‖1 - (u : ℂ) * c‖ + u ≤
      1 + (2 * u * (1 - c.re) - u ^ 2 * (1 - ‖c‖ ^ 2)) / (2 * (1 - u)) := by
  have he : ‖1 - (u : ℂ) * c‖ ^ 2 =
      1 + u ^ 2 * ‖c‖ ^ 2 - 2 * u * c.re := by
    simp [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul]
    ring
  rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith : 0 < 2 * (1 - u))]
  linarith only [he, sq_nonneg (‖1 - (u : ℂ) * c‖ - (1 - u))]

def charge (T u : ℝ) := u / (1-u) * (1 - (8/25 * T^2) * u^2)

theorem charge_bound (ht : 0 < T) (ht' : T ≤ 1) (hu : 0 < u) (hu' : u < 1)
    (h : Pair c d) (ha : Adjusted (price T) c d) :
    (2 * u * (1 - c.re) - u ^ 2 * (1 - ‖c‖ ^ 2)) / (2 * (1 - u)) +
      (u * ‖d‖)^2/2 ≤ charge T u * (1 - c.re) := by
  have hs := mul_le_mul_of_nonneg_left h.energy
      (mul_nonneg hu.le (sub_nonneg.mpr hu'.le))
  have h₁ := mul_le_mul_of_nonneg_left (discount ht ht' h ha) (sq_nonneg u)
  have h₂ : 0 < 1-u := sub_pos.mpr hu'
  unfold charge
  field_simp
  linarith only [hs,h₁]

theorem slot_upper (ht : 0 < T) (ht' : T ≤ 1) (hu : 0 < u) (hu' : u < 1)
    (h : Pair c d) (ha : Adjusted (price T) c d) :
    N u c d ≤ Real.exp (charge T u * (1 - c.re)) := by
  apply (factor h hu).trans
  have hbase := tangent c hu'
  rw [add_comm 1] at hbase
  have hs := hbase.trans (Real.add_one_le_exp _)
  apply (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (charge_bound ht ht' hu hu' h ha)

#print axioms discount
#print axioms tangent
#print axioms charge_bound
#print axioms slot_upper
end QuantumLearning.Fifth
