import GateTetraHistory

/-!
# A local trace identity with an arbitrary number of unfinished devices
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open QuantumLearning.Reset.Ports

variable {n : ℕ}

abbrev Stage := Fin n → Depth

def logbook (Z : Fin n → Mat Space) (X : Fin n → Mat Port) (s : Stage (n:=n)) :
    Mat (ListSpace n) :=
  Matrix.of fun u v => ∏ j, historyEntry (Z j) (X j) (s j) (u j) (v j)

def attach (i : Fin n) (k : Bool) (r a : D) (u : ListSpace n) :=
  Function.update u i (takePort k (r,a) (u i))

lemma logbook_empty (Z : Fin n → Mat Space) (X : Fin n → Mat Port) (u v : ListSpace n) :
    logbook Z X (fun _ => .fresh) u v = 1 := by simp [logbook,historyEntry]

lemma logbook_full (Z : Fin n → Mat Space) (X : Fin n → Mat Port) :
    logbook Z X (fun _ => .both) = Stream.tensor Z := by
  ext u v
  simp [logbook,historyEntry,Stream.tensor_apply]

lemma next_call {Z : Fin n → Mat Space} {X : Fin n → Mat Port}
    (h : ∀ j, preceding (Z j) (X j)) (s : Stage (n:=n)) (i : Fin n) (k : Bool)
    (hi : s i = beforeCall k) (u v : ListSpace n) (a b : D) :
    (∑ r : D, logbook Z X (Function.update s i (afterCall k))
        (attach i k r a u) (attach i k r b v)) =
      (1:Mat D) a b * logbook Z X s u v := by
  classical
  let w := ∏ j ∈ Finset.univ.erase i, historyEntry (Z j) (X j) (s j) (u j) (v j)
  have step (r : D) : logbook Z X (Function.update s i (afterCall k))
      (attach i k r a u) (attach i k r b v) =
      historyEntry (Z i) (X i) (afterCall k)
        (takePort k (r,a) (u i)) (takePort k (r,b) (v i)) * w := by
    unfold logbook
    rw [Matrix.of_apply,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [attach,Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      simp only [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have prev : logbook Z X s u v =
      historyEntry (Z i) (X i) (beforeCall k) (u i) (v i) * w := by
    rw [logbook,Matrix.of_apply,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),hi]
  simp only [step,← Finset.sum_mul,read_history (h i),prev,mul_assoc]

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.logbook_empty
#print axioms QuantumLearning.GateTetra.logbook_full
#print axioms QuantumLearning.GateTetra.next_call

