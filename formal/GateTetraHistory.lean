import GateTetraEquivalence

/-!
# The trace identities at both turns of an individual device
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

def preceding (Z : Mat Space) (X : Mat Port) : Prop :=
  Channel X ∧ ∀ u v : Port, ∀ a b : D, (∑ r : D, Z (u,(r,a)) (v,(r,b))) =
    (1:Mat D) a b * X u v

theorem preceding_exists {Z : Mat Space} (h : memory Z) : ∃ X, preceding Z X := by
  obtain ⟨X,Y,hx,hy,e⟩ := matching_earlier (physical h).1
  refine ⟨X,hx,?_⟩
  intro u v a b
  simp only [device,traceOut_smul] at e
  have hh := congrFun (congrFun e (a,timesOne.symm u)) (b,timesOne.symm v)
  have hs : (∑ r : D, Y (r,a) (r,b)) = (1:Mat D) a b := congrFun (congrFun hy.2 a) b
  simp only [Matrix.smul_apply,smul_eq_mul,traceOut,
    submatrix_apply,times,timesOne,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,
    kroneckerMap_apply,of_apply] at hh
  rw [← Finset.mul_sum,hs] at hh
  exact (mul_left_cancel₀ (by norm_num : (9:ℂ) ≠ 0) hh).trans (mul_comm _ _)

inductive Depth where | fresh | first | both

def historyEntry (Z : Mat Space) (X : Mat Port) : Depth → Space → Space → ℂ
  | .fresh, _, _ => 1
  | .first, u, v => X u.1 v.1
  | .both, u, v => Z u v

def takePort : Bool → Port → Space → Space
  | false, t, u => (t,u.2)
  | true, t, u => (u.1,t)

def beforeCall (k : Bool) : Depth := if k then .first else .fresh
def afterCall (k : Bool) : Depth := if k then .both else .first

lemma read_history {Z : Mat Space} {X : Mat Port} (h : preceding Z X) (k : Bool)
    (u v : Space) (a b : D) :
    (∑ r : D, historyEntry Z X (afterCall k)
      (takePort k (r,a) u) (takePort k (r,b) v)) =
    (1:Mat D) a b * historyEntry Z X (beforeCall k) u v := by
  cases k
  · rw [show beforeCall false = .fresh from rfl,historyEntry,mul_one]
    exact congrFun (congrFun h.1.2 a) b
  · exact h.2 u.1 v.1 a b

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.preceding_exists
#print axioms QuantumLearning.GateTetra.read_history

