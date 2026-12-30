import PaperAuditPooledBudget

/-!
# An exponential tail for every recorded use of a shared query budget
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

variable {n q m r : ℕ} {p : Law n}

lemma positive_rate : 0 ≤ rate ∧ rate ≤ 1 := by norm_num [rate]

lemma step_power {x b : ℝ} {n : ℕ} (hx : 0 ≤ x) (h : x^n ≤ b)
    (k : ℕ) (c : ℝ) (hc : b^k ≤ c) : x^(n*k) ≤ c := by
  rw [pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg hx _) h k).trans hc

lemma scale : rate ^ 10000 ≤ score * 0.9101 := by
  have hx := positive_rate.1
  have h2 : rate^2 ≤ 0.999895002757 := by norm_num [rate]
  have h4 := step_power hx h2 2 0.999790016539 (by norm_num)
  have h8 := step_power hx h4 2 0.999580077172 (by norm_num)
  have h16 := step_power hx h8 2 0.99916033068 (by norm_num)
  have h80 := step_power hx h16 5 0.995808697929 (by norm_num)
  have h400 := step_power hx h80 5 0.979218425031 (by norm_num)
  have h2000 := step_power hx h400 5 0.900322042247 (by norm_num)
  exact step_power hx h2000 5 _ (by norm_num [score])

lemma nonnegative {C : Mat (Answers n)} (h : Tree n q C p) (m : ℕ) : 0 ≤ within p m := by
  refine Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun x _ =>
    mul_nonneg ?_ (h.nonnegative g x)
  dsimp only
  split <;> norm_num

theorem headroom (h : Tree n q (start n) p) (hbudget : q ≤ 2*n+r) (m : ℕ) :
    discount^r * (score^m * within p m) ≤ rate^n := by
  have h₀ : 0 ≤ low 0 := by norm_num [low]
  have hp : 0 ≤ score^m * within p m :=
    mul_nonneg (pow_nonneg (by norm_num [score]) _) (nonnegative h m)
  apply le_of_mul_le_mul_left _ (pow_pos clean_price.1 (2*n))
  rw [← mul_assoc,← pow_add]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one clean_price.1.le clean_price.2 hbudget) hp).trans ?_
  refine (pooled h m).trans ((pow_le_pow_left₀ h₀ charge_check.2 n).trans_eq ?_)
  rw [mul_pow,pow_mul,mul_comm]

theorem grouped (h : Tree n q (start n) p) (hbudget : q ≤ 2*n+r)
    (hm : 10000*m ≤ n) : discount^r * within p m ≤ (0.9101:ℝ)^m := by
  have hv : 0 < score := by norm_num [score]
  apply le_of_mul_le_mul_left _ (pow_pos hv m)
  rw [mul_left_comm,← mul_pow]
  refine (headroom h hbudget m).trans
    ((pow_le_pow_of_le_one positive_rate.1 positive_rate.2 hm).trans ?_)
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg positive_rate.1 _) scale m

#print axioms scale
#print axioms headroom
#print axioms grouped
end QuantumLearning.GateTetra.Pooled
