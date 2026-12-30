import ParityGateTrace

/-!
# Partial traces across an arbitrary interleaving of pairs
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

variable {n : ℕ} {c : ℂ}

abbrev Stage := Fin n → Depth

def logbook (c : ℂ) (Z : Fin n → Mat Space) (X : Fin n → Mat Port) (s : Stage (n:=n)) :
    Mat (ListSpace n) :=
  Matrix.of fun u v => ∏ j, historyEntry c (Z j) (X j) (s j) (u j) (v j)

def attach (i : Fin n) (k : Bool) (r a : D) (u : ListSpace n) :=
  Function.update u i (takePort k (r,a) (u i))

lemma logbook_empty (Z : Fin n → Mat Space) (X : Fin n → Mat Port) (u v : ListSpace n) :
    logbook c Z X (fun _ => .fresh) u v = c^n := by simp [logbook,historyEntry]

lemma logbook_full (Z : Fin n → Mat Space) (X : Fin n → Mat Port) :
    logbook c Z X (fun _ => .both) = Stream.tensor Z := by
  ext u v
  simp [logbook,historyEntry,Stream.tensor_apply]

lemma next_call {Z : Fin n → Mat Space} {X : Fin n → Mat Port}
    (h : ∀ j, preceding c (Z j) (X j)) (s : Stage (n:=n)) (i : Fin n) (k : Bool)
    (hi : s i = beforeCall k) (u v : ListSpace n) (a b : D) :
    (∑ r : D, logbook c Z X (Function.update s i (afterCall k))
        (attach i k r a u) (attach i k r b v)) =
      (1:Mat D) a b * logbook c Z X s u v := by
  classical
  let w := ∏ j ∈ Finset.univ.erase i, historyEntry c (Z j) (X j) (s j) (u j) (v j)
  have step (r : D) : logbook c Z X (Function.update s i (afterCall k))
      (attach i k r a u) (attach i k r b v) =
      historyEntry c (Z i) (X i) (afterCall k)
        (takePort k (r,a) (u i)) (takePort k (r,b) (v i)) * w := by
    unfold logbook
    rw [Matrix.of_apply,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [attach,Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      simp only [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have prev : logbook c Z X s u v =
      historyEntry c (Z i) (X i) (beforeCall k) (u i) (v i) * w := by
    rw [logbook,Matrix.of_apply,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),hi]
  simp only [step,← Finset.sum_mul,read_history (h i),prev,mul_assoc]

end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.logbook_empty
#print axioms QuantumLearning.SwitchParity.logbook_full
#print axioms QuantumLearning.SwitchParity.next_call

