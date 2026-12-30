import PaperAuditPooledCall

/-!
# A product weight on all hidden assignments, with a separate count at each address
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
variable {n : ℕ} (K : Fin n → ℕ) (i : Fin n)

def bump := Function.update K i (K i + 1)
def ledger : Mat (Answers n) := Stream.tensor (n:=fun _ => Label) fun i => value (K i)
def insert (X : Mat Label) : Mat (Answers n) :=
  Stream.slot (n:=fun _ => Label) (fun j => value (K j)) i X
def rest := insert K i (vecMulVec (fun _ => (1 : ℂ)) (star (fun _ => 1)))
def idle := insert K i 1
def tally (g : Answers n) := Stream.tensor (n:=fun _ => Label) (fun i => terminal (g i))

lemma value_psd (k : ℕ) : (value k).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp ((read_psd 0).nonneg.trans (read 0 k))

lemma ledger_psd : (ledger K).PosSemidef :=
  Stream.tensor_psd fun _ => value_psd _

lemma tally_le (g : Answers n) : tally g ≤ ledger K :=
  WordFamily.tensor_mono (fun _ => read_psd _) (fun _ => read _ _)

lemma rest_psd : (rest K i).PosSemidef := by
  unfold rest insert Stream.slot
  apply Stream.tensor_psd
  intro j
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
    exact posSemidef_vecMulVec_self_star _
  rw [Function.update_of_ne h]
  exact value_psd _

lemma insert_apply (X : Mat Label) (x y : Answers n) :
    insert K i X x y = rest K i x y * X (x i) (y i) := by
  simp only [rest,insert,Stream.slot_apply,vecMulVec_apply,
    Pi.star_apply,star_one,mul_one,one_mul]
  rw [mul_comm]

lemma now : insert K i (value (K i)) = ledger K := by
  rw [insert,Stream.slot,ledger]
  congr 1
  ext j
  by_cases h : j = i
  · subst j; rw [Function.update_self]
  rw [Function.update_of_ne h]

lemma later : insert K i (value (K i+1)) = ledger (bump K i) := by
  rw [insert,Stream.slot,ledger,bump]
  congr 1
  funext j
  by_cases h : j = i
  · subst j; rw [Function.update_self,Function.update_self]
  rw [Function.update_of_ne h,Function.update_of_ne h]

#print axioms ledger_psd
#print axioms tally_le
#print axioms rest_psd
#print axioms now
#print axioms later
end QuantumLearning.GateTetra.Pooled
