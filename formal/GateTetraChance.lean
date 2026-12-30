import GateTetraStable

/-!
# One permissible error for every ten thousand labels
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker


variable {n : ℕ} {X : Label → Mat Space} {s t : ℝ}

def pass (X : Label → Mat Space) (E : Panel n) (m : ℕ) :=
  expected X E (fun d => if d ≤ m then 1 else 0)

lemma expectation_bound {E : Panel n} (h : channelFault X s) (hp : ∀ j, (E j).PosSemidef)
    (f k : ℕ → ℝ) (c : ℝ) (he : ∀ d, c * f d ≤ k d) :
    c * expected X E f ≤ expected X E k := by
  simp only [expected,Finset.mul_sum]
  exact Finset.sum_le_sum (fun g _ => Finset.sum_le_sum fun j _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (he _) (prob_pos h hp _ _))

lemma failure_formula {E : Panel n} {C : Mat Space → Prop} (he : admissibleOn C E)
    (h : ∀ j, C (X j)) (m : ℕ) :
    1 - pass X E m = expected X E (fun d => 1 - (if d ≤ m then 1 else 0)) := by
  have hx : expected X E (fun _ => 1) - pass X E m =
      expected X E (fun d => 1 - (if d ≤ m then 1 else 0)) := by
    simp only [expected,pass,sub_mul,Finset.sum_sub_distrib]
  rwa [expected_one he h] at hx

lemma ordinary_tail {E : Panel n} (he : admissibleOn memory E)
    (h : channelFault X s) (m : ℕ) :
    (1/2:ℝ)^m * pass X E m ≤ (1 - s*(1-optimum)/2)^n := by
  have hx := cost_moment h he (show 0 < (1/2:ℝ) by norm_num) (by norm_num)
  rw [show (1/2:ℝ)+(1-1/2)*rate s = 1-s*(1-optimum)/2 by unfold rate; ring] at hx
  refine le_trans (expectation_bound h he.1 _ _ _ ?_) hx
  intro d
  split
  next hd =>
    rw [mul_one]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
  next => rw [mul_zero]; positivity

lemma perfect_tail (h : channelFault X s) (n m : ℕ) :
    (2:ℝ)^m * (1 - pass X (built effect : Panel n) m) ≤ (1 + (1-s))^n := by
  have hx := effect_moment (n:=n) h (show (1:ℝ) ≤ 2 by norm_num)
  norm_num at hx
  rw [failure_formula (joint_list n) (fun j => (h.2.2 j).1)]
  refine le_trans (expectation_bound h (joint_list n).1 _ _ _ ?_) hx
  intro d
  split
  next => rw [sub_self,mul_zero]; positivity
  next hd =>
    rw [sub_zero,mul_one]
    exact pow_le_pow_right₀ (by norm_num) (le_of_not_ge hd)

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.expectation_bound
#print axioms QuantumLearning.GateTetra.failure_formula
#print axioms QuantumLearning.GateTetra.ordinary_tail
#print axioms QuantumLearning.GateTetra.perfect_tail

