import PaperAuditFifthChord
import PaperAuditFifthDisk

/-!
# Tangent estimates for the phase and the visibility
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {T v : ℝ}

theorem exp_lower (hv : 0 < v) :
    ((1 + (7/16)/v)/2)^2 / (31/20) ≤ Real.exp (-(penalty v)) := by
  let w := ((7/16)/v - 1)/2
  have ht : 0 ≤ (1 + (7/16)/v)/2 := by positivity
  have h : (1 + (7/16)/v)/2 ≤ Real.exp w := by
    rw [show (1 + (7/16)/v)/2 = w + 1 by unfold w; ring]
    exact Real.add_one_le_exp w
  rw [show -penalty v = w + w - 7/16 by unfold w penalty; ring, Real.exp_sub,
    Real.exp_add, ← sq]
  exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ ht h 2) (Real.exp_pos _) exp_short

theorem sin_lower (ht : 0 < T) (ht' : T ≤ 1) (hv : 0 < v) :
    1467/2000 * T * v * (1 - sine_loss v * T^2) ≤ Real.sin (price T * v / 2) := by
  have hp := price_pos ht ht'
  have hmax : price T * v / 2 ≤ 1467/2000 * T * v := by
    unfold price
    linarith only [show 0 ≤ T^3 * v by positivity]
  have hx : 0 ≤ price T * v / 2 := by positivity
  apply le_trans _ (Real.sin_ge_sub_cube hx)
  have hm := pow_le_pow_left₀ hx hmax 3
  unfold price at hm ⊢
  unfold sine_loss
  linarith only [hm, show 0 ≤ T^3 * v^3 by positivity]

#print axioms exp_lower
#print axioms sin_lower
end QuantumLearning.Fifth
