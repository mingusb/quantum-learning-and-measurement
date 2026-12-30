import GateTetraGates

/-!
# Discarding the second output
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

def lift (A : Mat Core) : Mat Space :=
  Matrix.of fun i j => if i.2.1 = j.2.1 then A (i.1,i.2.2) (j.1,j.2.2) else 0

lemma lift_pair (A : Mat Core) (p q : Port) (Y : Mat Port) :
    (∑ i : Port, ∑ j : Port, lift A (p,i) (q,j) * Y j i) =
    ∑ i : D, ∑ j : D, A (p,i) (q,j) * traceOut Y j i := by
  have one (x i : D) :
      (∑ j : Port, lift A (p,(x,i)) (q,j) * Y j (x,i)) =
        ∑ j : D, A (p,i) (q,j) * Y (x,j) (x,i) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · simp [lift]
    intro y _ hy
    simp [lift,Ne.symm hy]
  rw [Fintype.sum_prod_type]
  simp_rw [one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [traceOut,of_apply,Finset.mul_sum]

lemma lift_trace (A : Mat Core) (X Y : Mat Port) :
    (lift A * (X ⊗ₖ Y)).trace =
    (A * (X ⊗ₖ traceOut Y)).trace := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,kroneckerMap_apply]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  conv_lhs =>
    arg 2; ext i; rw [Fintype.sum_prod_type]
  conv_rhs =>
    arg 2; ext i; rw [Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  simp only [mul_left_comm _ (X q p), ← Finset.mul_sum, lift_pair]

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.lift_pair
#print axioms QuantumLearning.GateTetra.lift_trace

