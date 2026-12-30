import PaperAuditRotationCircuit

/-!
# A threshold for every list length
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Rotations

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open QuantumLearning.GateTetra

variable {n : ℕ} {X : Label → Mat Space} {s : ℝ}

theorem strict_tail (h : channelFault X s) (n m : ℕ) :
    (2:ℝ)^(m+1) * (1 - pass X (built effect : Panel n) m) ≤ (1 + (1-s))^n := by
  have hx := effect_moment (n:=n) h (show (1:ℝ) ≤ 2 by norm_num)
  norm_num at hx
  rw [failure_formula (joint_list n) (fun j => (h.2.2 j).1)]
  refine le_trans (expectation_bound h (joint_list n).1 _ _ _ ?_) hx
  intro d
  split
  next => rw [sub_self,mul_zero]; positivity
  next hd =>
    rw [sub_zero,mul_one]
    exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt (lt_of_not_ge hd))

theorem first_test (h : channelFault X s) (hs : 0.99999 ≤ s) (n : ℕ) :
    1 - (0.56:ℝ)^(n/10000+1) ≤ pass X (built effect : Panel n) (n/10000) := by
  rw [sub_le_comm]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(n/10000+1))
  rw [← mul_pow,show 2 * (0.56:ℝ) = 1.12 by norm_num]
  refine (strict_tail h n _).trans ?_
  have hu : n ≤ 10000*(n/10000+1) := by omega
  apply (pow_le_pow_right₀ (by linarith [h.2.1] : 1 ≤ 1 + (1-s)) hu).trans
  rw [pow_mul]
  exact pow_le_pow_left₀ (Even.pow_nonneg (by decide : Even 10000) _) (joint_rate h hs) _

theorem second_test (h : channelFault X s) (hs : 0.99999 ≤ s) {E : Panel n}
    (he : admissibleOn memory E) : pass X E (n/10000) ≤ (0.93:ℝ)^(n/10000) := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1/2:ℝ)^(n/10000))
  rw [← mul_pow,show 1/2 * (0.93:ℝ) = 0.465 by norm_num]
  refine (ordinary_tail he h _).trans ?_
  have ha : 0 ≤ 1 - s*(1-optimum)/2 := by
    nlinarith only [h.1,h.2.1,mul_nonneg h.1 optimum_pos.le]
  have hb : 1 - s*(1-optimum)/2 ≤ 1 := by
    have he' : 0 ≤ 1 - optimum := by linarith [error_bounds.1]
    linarith only [mul_nonneg h.1 he']
  apply (pow_le_pow_of_le_one ha hb (Nat.mul_div_le n 10000)).trans
  rw [pow_mul]
  exact pow_le_pow_left₀ (Even.pow_nonneg (by decide : Even 10000) _) (ordinary_rate h hs) _

end QuantumLearning.PaperAudit.Rotations

#print axioms QuantumLearning.PaperAudit.Rotations.strict_tail
#print axioms QuantumLearning.PaperAudit.Rotations.first_test
#print axioms QuantumLearning.PaperAudit.Rotations.second_test
