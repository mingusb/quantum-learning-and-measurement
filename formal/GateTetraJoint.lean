import GateTetraEffects
import GateTetraNormalize

/-!
# A two-slot general tester with zero error
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

def route : Slots 2 D ≃ Space where
  toFun s := (s 0,s 1)
  invFun p := ![p.1,p.2]
  left_inv s := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

def routed (H : Mat Space) : Mat (Slots 2 D) := H.submatrix route route

lemma routed_sum (H : Label → Mat Space) : (∑ g, routed (H g)) = routed (∑ g, H g) := by
  ext
  simp [routed,Matrix.sum_apply]

lemma routed_trace (H : Mat Space) (X : Fin 2 → Mat Port) :
    (routed H * Phase.tensor X).trace = (H * (X 0 ⊗ₖ X 1)).trace := by
  have ht : Phase.tensor X = routed (X 0 ⊗ₖ X 1) := by
    ext i j
    simp [routed,Phase.tensor,Fin.prod_univ_two]
    rfl
  rw [ht,routed,routed,submatrix_mul_equiv]
  exact route.sum_comp fun i => (H * (X 0 ⊗ₖ X 1)) i i

theorem admissible : JointTester (fun g => routed (effect g)) := by
  refine ⟨fun g => (valid_effect g).submatrix _, fun X h => ?_⟩
  rw [routed_sum,total,routed_trace]
  exact normalized_W (h 0) (h 1)

lemma gate_prob (A : Mat Space) (g : Label) :
    (A * (choiOp (gate g) ⊗ₖ choiOp (gate g))).trace = (Sᴴ * A * S) g g := by
  rw [choiOp, ← product_outer,trace_outer,Matrix.mul_assoc,Matrix.mul_apply]
  simp only [dotProduct,mulVec,conjTranspose_apply,S,of_apply,Pi.star_apply,Matrix.mul_apply]

theorem perfect (g k : Label) :
    (routed (effect g) * copies 2 (choiOp (gate k))).trace = if g = k then 1 else 0 := by
  rw [copies,routed_trace,gate_prob,classified]
  simp [P,eq_comm]

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.routed_sum
#print axioms QuantumLearning.GateTetra.routed_trace
#print axioms QuantumLearning.GateTetra.admissible
#print axioms QuantumLearning.GateTetra.gate_prob
#print axioms QuantumLearning.GateTetra.perfect

