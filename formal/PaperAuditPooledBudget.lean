import PaperAuditPooledDepth

/-!
# A bound for any total budget and any tolerated number of errors
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

variable {n q : ℕ} {p : Law n}

def start (n : ℕ) : Mat (Answers n) := Stream.tensor (n:= fun _ => Label)
    (fun _ : Fin n => uniform)

lemma start_entry (x y : Answers n) : start n x y = (1/4:ℂ)^n := by
  simp [start,Stream.tensor_apply,uniform]

lemma initial_single : (uniform * value 0).trace = ((low 0 : ℝ):ℂ) := by
  rw [value,charge,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,
    flat.idem,trace_sub,trace_smul,trace_smul]
  have hh : uniform.trace = 1 := by
    norm_num [uniform,Matrix.trace,Label,Fin.sum_univ_four]
  rw [hh]
  simp only [Complex.real_smul,Complex.ofReal_sub]
  ring

lemma initial (n : ℕ) : bank (fun _ : Fin n => 0) (start n) = (low 0)^n := by
  rw [bank,rp,ledger,start,Stream.tensor_pair]
  simp only [initial_single,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← Complex.ofReal_pow,Complex.ofReal_re]

lemma power {C : Mat (Answers n)} (h : Tree n q C p) (m : ℕ) :
    score^m * within p m ≤ moment p := by
  simp only [within,moment,average,Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (h.nonnegative g x)
  have hp : 0 ≤ score := by norm_num [score]
  split
  next hm =>
    rw [mul_one]
    exact pow_le_pow_of_le_one hp (by norm_num [score]) hm
  rw [mul_zero]
  exact pow_nonneg hp _

theorem pooled (h : Tree n q (start n) p) (m : ℕ) :
    discount^q * (score^m * within p m) ≤ (low 0)^n :=
  (mul_le_mul_of_nonneg_left (power h m) (pow_nonneg clean_price.1.le _)).trans
    ((h.pays (fun _ => 0)).trans_eq (initial n))

#print axioms start_entry
#print axioms initial
#print axioms power
#print axioms pooled
end QuantumLearning.GateTetra.Pooled
