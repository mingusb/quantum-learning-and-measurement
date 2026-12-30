import PaperAuditPooledTable

/-!
# One query may act on a device entangled with the entire register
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

abbrev address (i : Fin n) (x : Answers n) : Label := x i

def routing (i : Fin n) (x : Answers n × D) := (x.1,(x.1 i,x.2))

def expand (M : Mat (Label × D)) : Mat (Answers n × D) :=
  (rest K i ⊗ₖ M).submatrix (routing i) (routing i)

lemma expand_pos {M : Mat (Label × D)} (h : M.PosSemidef) :
    (expand K i M).PosSemidef :=
  ((rest_psd K i).kronecker h).submatrix _

lemma expand_linear (X Y : Mat (Label × D)) :
    expand K i (X-clean • Y) = expand K i X - clean • expand K i Y := by
  ext
  simp only [expand,submatrix_apply,kroneckerMap_apply,Matrix.sub_apply,Matrix.smul_apply,
    Complex.real_smul]
  ring

lemma expand_wire (T : Mat Label) :
    expand K i (carryWire T) = carryWire (insert K i T) := by
  ext ⟨x,m⟩ ⟨y,q⟩
  simp only [expand,submatrix_apply,kroneckerMap_apply,carryWire,routing,insert_apply,mul_assoc]

lemma expand_pull (T : Mat Label) :
    expand K i (oracleᴴ * carryWire T * oracle) =
      (select (address i))ᴴ * carryWire (insert K i T) * select (address i) := by
  ext ⟨x,m⟩ ⟨y,q⟩
  simp only [expand,submatrix_apply,kroneckerMap_apply,routing,oracle,
    pull_entry,id_eq,insert_apply,address]
  rw [mul_assoc]

theorem at_address :
    clean • ((select (address i))ᴴ * carryWire (ledger (bump K i)) * select (address i)) ≤
      carryWire (ledger K) := by
  have h := expand_pos K i (Matrix.le_iff.mp (one_call (K i)))
  rwa [expand_linear,expand_wire,expand_pull,now,later,← Matrix.le_iff] at h

#print axioms expand_pos
#print axioms expand_pull
#print axioms at_address
end QuantumLearning.GateTetra.Pooled
