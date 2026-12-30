import ParityGateBasis

/-!
# Two output trace identities for a chronological pair of ports
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

abbrev ListSpace (n : ℕ) := Fin n → Space
abbrev Assignment (n : ℕ) := Fin n → Label
abbrev Order (n : ℕ) := Fin n → Bool
abbrev Panel (n : ℕ) := (Order n × Bool) → Mat (ListSpace n)

/-- The two partial traces of a (possibly scaled) two-call process. -/
def preceding (c : ℂ) (Z : Mat Space) (X : Mat Port) : Prop :=
  (∀ a b : D, (∑ r : D, X (r,a) (r,b)) = (1:Mat D) a b * c) ∧
  ∀ u v : Port, ∀ a b : D, (∑ r : D, Z (u,(r,a)) (v,(r,b))) = (1:Mat D) a b * X u v

inductive Depth where | fresh | first | both

def historyEntry (c : ℂ) (Z : Mat Space) (X : Mat Port) : Depth → Space → Space → ℂ
  | .fresh, _, _ => c
  | .first, u, v => X u.1 v.1
  | .both, u, v => Z u v

def takePort : Bool → Port → Space → Space
  | false, t, u => (t,u.2)
  | true, t, u => (u.1,t)

def beforeCall (k : Bool) : Depth := if k then .first else .fresh
def afterCall (k : Bool) : Depth := if k then .both else .first

lemma read_history {c : ℂ} {Z : Mat Space} {X : Mat Port} (h : preceding c Z X) (k : Bool)
    (u v : Space) (a b : D) :
    (∑ r : D, historyEntry c Z X (afterCall k)
      (takePort k (r,a) u) (takePort k (r,b) v)) =
    (1:Mat D) a b * historyEntry c Z X (beforeCall k) u v := by
  cases k
  · exact h.1 a b
  · exact h.2 u.1 v.1 a b

end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.read_history

