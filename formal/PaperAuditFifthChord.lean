import PaperAuditFifthMargin

/-!
# Interpolating between zero and unit squared advantage
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {v t : ℝ}

def sine_loss (v : ℝ) := 1/18 + 9/100 * v^2
def envelope (v : ℝ) :=
  1467/2000 * v * ((1 + (7/16)/v)/2)^2 / (31/20)

theorem endpoint_one (hv : 7/23 ≤ v) (hv' : v ≤ 1) :
    1/5 ≤ envelope v * (1 - sine_loss v) * (1 + rebate v) := by
  have hp : 0 < v := by linarith only [hv]
  have h := margin_pos hv hv'
  unfold margin at h
  unfold envelope sine_loss rebate penalty
  field_simp
  linarith only [h]

theorem endpoint_zero (hv : 0 < v) : 1/5 ≤ envelope v := by
  unfold envelope
  field_simp
  linarith only [hv, sq_nonneg (v - 7/16)]

theorem chord (hv : 7/23 ≤ v) (hv' : v ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/5 ≤ envelope v * (1 - sine_loss v * t) * (1 + rebate v * t) := by
  have hp : 0 < v := by linarith only [hv]
  have h₀ := endpoint_zero hp
  have h₁ := endpoint_one hv hv'
  have h₂ : 0 ≤ envelope v * sine_loss v * rebate v * t * (1-t) := by
    have hq := penalty_nonneg hv
    have hs := sub_nonneg.mpr ht'
    unfold envelope sine_loss rebate
    positivity
  linarith only [h₂, mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_right h₁ ht]

#print axioms endpoint_one
#print axioms endpoint_zero
#print axioms chord
end QuantumLearning.Fifth
