import RetryProbe

/-! # Recovering the four-column Born calculation from the running program -/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1040000

open scoped Kronecker

variable {n : ℕ} {J : Type} [Fintype J] (F : Substitution n J) (z : Answers n)

lemma last_value (i : Fin n) (v : Ket) (f : Reply → ℝ) :
    Circuit.val F 0 z (lateCall i true) v f =
      weight (complement * (tick (z i) * v)) * f (true,0) +
        ∑ j, Complex.normSq ((frameᴴ * (tick (z i) * v)) j ()) * f (true,j) := by
  simp only [lateCall,ite_true,Circuit.val_clean,Circuit.val,Fintype.sum_option,
    endRead,announce,Option.getD_none,Option.getD_some,row_prob]

lemma late_value {k : ℝ} (hk : w k < x) (i : Fin n) (f : Reply → ℝ) :
    Circuit.val F 0 z (lateCall i true)
      (again k * (post * slot (z i))) f = rate k * f (true,z i) := by
  rw [← Matrix.mul_assoc (again k) post,last_value,third_vector,← Matrix.mul_assoc complement,
    (retry_readout k).2,Matrix.zero_mul,weight_zero,zero_mul,zero_add]
  have hh (j : Label) : Complex.normSq ((frameᴴ * (call (again k * post) *
      slot (z i))) j ()) = if j=z i then rate k else 0 := by
    rw [← Matrix.mul_assoc,select_slot,third_law hk]
  simp [hh]

lemma probe_clean {k : ℝ} (hk : w k < x) (i : Fin n) (f : Reply → ℝ) :
    Circuit.val F 0 z (probe hk i true) seed f =
      rate k * f (true,z i) +
      ∑ j, Complex.normSq ((guess k * post) j (z i)) * f (false,j) := by
  rw [probe,Circuit.val_clean,Circuit.val,Fintype.sum_unique,Circuit.val_clean]
  change Circuit.val F 0 z (splitGate hk i true)
    (tick (z i) * (step * (tick (z i) * seed))) f = _
  rw [second_vector,splitGate,Circuit.val,Fintype.sum_option,Fintype.sum_option]
  simp only [follow,splitRead,late_value F z hk,announce,Circuit.val,Option.getD_none,
    Option.getD_some,row_prob,← Matrix.mul_assoc rest post,← Matrix.mul_assoc (guess k) post,on_rest,Matrix.zero_mul,weight_zero,
    zero_mul,zero_add,select_slot]

def missed (g : Label) (a : Reply) : ℝ := if a.2 = g then 0 else 1
def used (a : Reply) : ℝ := if a.1 then 1 else 0

theorem clean_miss {k : ℝ} (hk : w k < x) (i : Fin n) :
    Circuit.val F 0 z (probe hk i true) seed (missed (z i)) = cleanError k := by
  rw [probe_clean,← error_prob hk (z i)]
  simp only [missed,ite_true,mul_zero,zero_add,miss]
  apply Finset.sum_congr rfl
  intro j _
  rw [third_law hk]
  split <;> simp

theorem clean_retry {k : ℝ} (hk : w k < x) (i : Fin n) :
    Circuit.val F 0 z (probe hk i true) seed used = rate k := by
  rw [probe_clean]
  simp [used]

end QuantumLearning.GateTetra.Retry

#print axioms QuantumLearning.GateTetra.Retry.late_value
#print axioms QuantumLearning.GateTetra.Retry.clean_miss
#print axioms QuantumLearning.GateTetra.Retry.clean_retry
