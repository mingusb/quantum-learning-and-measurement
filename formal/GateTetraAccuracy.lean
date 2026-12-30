import GateTetraNoiseCheck
import GateTetraHalfCheck

/-!
# A fixed positive error tolerance separates the testers under noise
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker


variable {n : ℕ} {X : Label → Mat Space} {s : ℝ}

private lemma before {a b k l : ℝ} {n : ℕ} (h : k < a^n ∧ a^n < l)
    (h0 : 0 ≤ a) (hab : a ≤ b) {m : ℕ} (hb : b ≤ 1) (hm : m ≤ n) :
    k < b^m := by
  exact h.1.trans_le ((pow_le_pow_left₀ h0 hab n).trans
    (pow_le_pow_of_le_one (h0.trans hab) hb hm))

private lemma after {a b k l : ℝ} {n : ℕ} (h : k < b^n ∧ b^n < l)
    (h0 : 0 ≤ a) (hab : a ≤ b) {m : ℕ} (ha : a ≤ 1) (hm : n ≤ m) :
    a^m < l := by
  exact ((pow_le_pow_of_le_one h0 ha hm).trans (pow_le_pow_left₀ h0 hab n)).trans_lt h.2

private lemma control {a b k l : ℝ} {n : ℕ} (h : k < b^n ∧ b^n < l)
    (h0 : 0 ≤ a) (hab : a ≤ b) : a^n ≤ l := (pow_le_pow_left₀ h0 hab n).trans h.2.le

theorem crossing (n : ℕ) :
    optimum ^ n < 1/2 ↔ 4474 ≤ n := by
  have h0 : 0 ≤ optimum := optimum_pos.le
  have h1 : optimum ≤ 1 := by linarith [error_bounds.1]
  constructor
  · intro h
    by_contra! hn
    have hl := before before_half (by norm_num) optimum_digits.1.le h1 (show n ≤ 4473 by omega)
    exact (show (1/2:ℝ) < 0.500002 by norm_num).not_ge (hl.trans h).le
  intro hn
  exact (after after_half h0 optimum_digits.2.le h1 hn).trans (by norm_num)

lemma ordinary_rate (h : channelFault X s) (hs : 0.99999 ≤ s) :
    (1 - s*(1-optimum)/2)^10000 ≤ 0.465 := by
  have ha : 0 ≤ 1 - s*(1-optimum)/2 := by
    nlinarith only [h.1,h.2.1,mul_nonneg h.1 optimum_pos.le]
  have hb : 1 - s*(1-optimum)/2 ≤ 0.99992254 := by
    linarith only [mul_le_mul hs error_bounds.1.le (by norm_num) h.1]
  exact control noise_cap ha hb

lemma joint_rate (h : channelFault X s) (hs : 0.99999 ≤ s) :
    (1 + (1-s))^10000 ≤ 1.12 := by
  have hl : 0 ≤ 1 + (1-s) := by linarith [h.2.1]
  exact control noise_floor hl (by linarith)

theorem ordinary_accuracy (h : channelFault X s) (hs : 0.99999 ≤ s) (m : ℕ)
    {E : Panel (10000*m)} (he : admissibleOn memory E) : pass X E m ≤ (0.93:ℝ)^m := by
  have hu := ordinary_tail he h m
  rw [pow_mul] at hu
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1/2:ℝ)^m)
  rw [← mul_pow,show 1/2 * (0.93:ℝ) = 0.465 by norm_num]
  apply hu.trans
  apply pow_le_pow_left₀ _ (ordinary_rate h hs)
  exact Even.pow_nonneg (by decide : Even 10000) _

theorem joint_accuracy (h : channelFault X s) (hs : 0.99999 ≤ s) (m : ℕ) :
    1 - (0.56:ℝ)^m ≤ pass X (built effect : Panel (10000*m)) m := by
  rw [sub_le_comm]
  have hu := perfect_tail h (10000*m) m
  rw [pow_mul] at hu
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^m)
  rw [← mul_pow,show 2 * (0.56:ℝ) = 1.12 by norm_num]
  exact hu.trans (pow_le_pow_left₀ (Even.pow_nonneg (by decide : Even 10000) _) (joint_rate h hs) _)

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.crossing
#print axioms QuantumLearning.GateTetra.ordinary_rate
#print axioms QuantumLearning.GateTetra.joint_rate
#print axioms QuantumLearning.GateTetra.ordinary_accuracy
#print axioms QuantumLearning.GateTetra.joint_accuracy

