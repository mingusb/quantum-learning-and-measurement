import GateTetraChain
import GateTetraValue

/-!
# Every pure input, isometric memory update and terminal measurement
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

variable {m n : Type} [Fintype m] [Fintype n]

def prepare (v : Matrix m D ℂ) : Matrix (D × m) Port ℂ :=
  (1 : Mat D) ⊗ₖ v

lemma prepare_gram (v : Matrix m D ℂ) :
    (prepare v)ᴴ * prepare v = carry D (vᴴ * v) := by
  rw [prepare,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    Matrix.one_mul,carry]

def strategy (A : Matrix (D × n) Port ℂ) (E : Label → Mat (D × n)) (g : Label) :=
  (chain A)ᴴ * E g * chain A

variable [DecidableEq n]

lemma strategy_total (A : Matrix (D × n) Port ℂ) (E : Label → Mat (D × n)) (he : ∑ g, E g = 1) :
    (∑ g, strategy A E g) = (chain A)ᴴ * chain A := by
  simp only [strategy,← Matrix.sum_mul,← Matrix.mul_sum,he,Matrix.mul_one]

theorem circuit_bound [DecidableEq m] (v : Matrix m D ℂ) (hv : (vᴴ * v).trace = 1)
    (T : Matrix (D × n) (D × m) ℂ) (ht : Tᴴ * T = 1) (E : Label → Mat (D × n))
    (hp : ∀ i, (E i).PosSemidef) (he : ∑ g, E g = 1) :
    success (strategy (T * prepare v) E) ≤ optimum := by
  apply success_bound (F:=strategy (T * prepare v) E) (fun i => (hp i).conjTranspose_mul_mul_same _)
  rw [strategy_total _ _ he]
  have h := chain_normal (T * prepare v) 1 zero_le_one _ hv (by
    rw [one_smul,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Tᴴ,ht,
      Matrix.one_mul,prepare_gram])
  rwa [one_smul] at h

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.prepare_gram
#print axioms QuantumLearning.GateTetra.strategy_total
#print axioms QuantumLearning.GateTetra.circuit_bound

