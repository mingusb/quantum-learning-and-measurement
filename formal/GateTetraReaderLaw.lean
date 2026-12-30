import GateTetraReadout

/-!
# The product record for arbitrary channel assignments and error tolerances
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

def readerRecord (n : ℕ) : Report n := fun b g => ∏ i, boxEffect b i (g i)

theorem reader_probability (b : Slots n) (g : Answers n) :
    readerRecord n b g =
    (built (strategy wire measure) g * Stream.tensor (productCalls b)).trace := by
  rw [built,Stream.tensor_pair]
  rfl

theorem reader_score (A B : Label → Mat Port) (m : ℕ) :
    boxRate (readerRecord n) A B m =
    pass (fun j => A j ⊗ₖ B j) (built (strategy wire measure) : Panel n) m := by
  unfold boxRate pass expected prob
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun k _ => ?_
  rw [reader_probability]
  rfl

lemma reader_positive (j : Label) : (strategy wire measure j).PosSemidef :=
  (valid_measure j).conjTranspose_mul_mul_same _

theorem reader_exact (n : ℕ) :
    boxRate (readerRecord n) (fun j => choiOp (gate j))
      (fun j => choiOp (gate j)) 0 = optimum^n := by
  rw [reader_score]
  change pass guess (built (strategy wire measure) : Panel n) 0 = _
  rw [pass_exact,repeat_score reader_positive,outcomes_eq,attained]

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.reader_probability
#print axioms QuantumLearning.GateTetra.reader_score
#print axioms QuantumLearning.GateTetra.reader_positive
#print axioms QuantumLearning.GateTetra.reader_exact

