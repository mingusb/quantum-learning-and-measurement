import PaperAuditPooledTree

/-!
# An arbitrary recorded schedule pays once for each query
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

variable {n q : ℕ} {C : Mat (Answers n)} {p : Law n}

lemma clean_price : 0 < discount ∧ discount ≤ 1 := by norm_num [discount]

lemma update {h t u v w : ℝ} (hq : discount^q * t ≤ v) (hr : discount^q * u ≤ w)
    (hx : discount*((1-fault)*v+fault*w) ≤ h) :
    discount^(q+1)*((1-fault)*t+fault*u) ≤ h := by
  refine le_trans ?_ hx
  rw [pow_succ',mul_assoc,mul_add (discount^q),mul_left_comm (discount^q),
    mul_left_comm (discount^q) fault]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hq (by norm_num [fault]))
      (mul_le_mul_of_nonneg_left hr (by norm_num [fault]))) clean_price.1.le

theorem Tree.pays (h : Tree n q C p) (K : Fin n → ℕ) :
    discount ^ q * moment p ≤ bank K C := by
  induction h generalizing K with
  | stop hc g =>
    apply le_trans _ (terminal_bound K hc g)
    apply mul_le_of_le_one_left _ (pow_le_one₀ clean_price.1.le clean_price.2)
    rw [paid]
    exact rp_nonneg hc (Stream.tensor_psd fun _ => read_psd _)
  | record _ ih =>
    rw [moment,average_sum,bank_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => ih j K
  | call i hb hx he _ _ h0 h1 =>
    rw [moment,average_mix]
    exact update (h0 (bump K i)) (h1 (bump K i)) (combined K i hb hx he)

#print axioms update
#print axioms Tree.pays
end QuantumLearning.GateTetra.Pooled
