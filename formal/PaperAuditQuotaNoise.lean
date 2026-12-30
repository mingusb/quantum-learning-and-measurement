import PaperAuditQuotaCircuit
import PaperAuditMDiscount

/-!
# Opposite bounds with independent substitutions at each call
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Quota

open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

open Set Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Kronecker
open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open QuantumLearning.GateTetra QuantumLearning.Reset.Ports

variable {n m : ℕ}

open QuantumLearning.PaperAudit.Rotations

variable {X : Label → Mat Space} {s : ℝ}

theorem sequential_bound (h : channelFault X s) (hs : 0.99999 ≤ s)
    {E : Panel n} (he : admissibleOn memory E) (hn : 10000*m ≤ n) :
    pass X E m ≤ (0.895:ℝ)^m := by
  let b := 1 - s*(1-optimum) + s*(1-optimum)*(13/20)
  have hx : (0:ℝ) ≤ s * (1-optimum) := mul_nonneg h.1 (by linarith [error_bounds.1])
  have h₀ : 0 ≤ b := by
    have hr := rate_pos h
    unfold rate at hr
    unfold b
    linarith only [hx,hr]
  have h₁ : b ≤ 1 - (0.99999:ℝ)*0.00015494*(1 - 13/20) := by
    have he' : (0.00015494:ℝ) ≤ 1-optimum := by linarith only [error_bounds.1]
    unfold b
    linarith only [mul_le_mul hs he' (by norm_num) h.1]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (13/20:ℝ)^m)
  rw [← mul_pow]
  refine (charge_quota he h m (13/20) ⟨by norm_num,by norm_num⟩).trans ?_
  change b^n ≤ _
  apply (pow_le_pow_of_le_one h₀ (h₁.trans (by norm_num)) hn).trans
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg h₀ _)
    ((pow_le_pow_left₀ h₀ h₁ 10000).trans lower_discount) _

theorem tester_bound (h : channelFault X s) (hs : 0.99999 ≤ s)
    {q : ℕ} (hn : n ≤ 10000*q) (m : ℕ) :
    (10:ℝ)^(m+1) * (1 - pass X (built effect : Panel n) m) ≤ (10*0.246:ℝ)^q := by
  have hx := effect_moment (n:=n) h (show (1:ℝ) ≤ 10 by norm_num)
  have ht : (1:ℝ) + (10-1)*(1-s) ≤ 1 + 0.00001*9 := by linarith only [hs]
  have hl : (1:ℝ) ≤ 1 + (10-1)*(1-s) := by linarith only [h.2.1]
  rw [failure_formula (joint_list n) (fun j => (h.2.2 j).1)]
  refine le_trans (expectation_bound h (joint_list n).1 _ _ _ ?_) (hx.trans ?_)
  · intro d
    split
    next => rw [sub_self,mul_zero]; positivity
    next hd =>
      rw [sub_zero,mul_one]
      exact pow_le_pow_right₀ (by norm_num) (Nat.lt_of_not_ge hd)
  · apply (pow_le_pow_right₀ hl hn).trans
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hl) _)
      ((pow_le_pow_left₀ (zero_le_one.trans hl) ht 10000).trans upper_discount) _

#print axioms sequential_bound
#print axioms tester_bound
end QuantumLearning.PaperAudit.Quota
