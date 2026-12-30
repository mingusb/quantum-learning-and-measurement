import GateTetraWire

/-!
# The entire lab marginal after summing over the new output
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

variable {L M : Type} [Fintype L] [Fintype M]

omit [Fintype L] in
lemma through_two {Z : Fin n → Mat Space} {X : Fin n → Mat Port}
    (h : ∀ j, preceding (Z j) (X j)) (s : Stage (n:=n)) (i : Fin n) (k : Bool)
    (hi : s i = beforeCall k) (W : Matrix (D × L) (ListSpace n) ℂ) (a b : D) :
    (∑ r : D, (lane a W * pull (attach i k r a)) *
      logbook Z X (Function.update s i (afterCall k)) *
      (lane b W * pull (attach i k r b))ᴴ) =
    if a=b then lane a W * logbook Z X s * (lane b W)ᴴ else 0 := by
  let Y := logbook Z X (Function.update s i (afterCall k))
  have he (r : D) : (lane a W * pull (attach i k r a)) * Y *
      (lane b W * pull (attach i k r b))ᴴ =
      lane a W * (pull (attach i k r a) * Y * (pull (attach i k r b))ᴴ) * (lane b W)ᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  dsimp only [Y] at he
  simp_rw [he]
  rw [← Matrix.sum_mul,← Matrix.mul_sum]
  rw [through_port h s i k hi]
  split <;> simp

omit [Fintype L] in
lemma marginal_wire {Z : Fin n → Mat Space} {X : Fin n → Mat Port}
    (h : ∀ j, preceding (Z j) (X j)) (s : Stage (n:=n)) (i : Fin n) (k : Bool)
    (hi : s i = beforeCall k) (W : Matrix (D × L) (ListSpace n) ℂ) :
    (∑ r, lane r (connect i k W) * logbook Z X (Function.update s i (afterCall k)) *
      (lane r (connect i k W))ᴴ) =
    ∑ a, lane a W * logbook Z X s * (lane a W)ᴴ := by
  simp only [lane_connect,Matrix.conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [through_two h s i k hi]
  simp

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.through_two
#print axioms QuantumLearning.GateTetra.marginal_wire

