import ResetBridgePredictUniform
import LearnBridgeMinimax
import ResetBridgeHermitianNorm
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.FinitePorts
open QuantumLearning.CombFactor QuantumLearning.Block.Last CalibrationDecisions

variable {p : List Port} {a : Port} {T U A B Ω : Type}
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype U] [DecidableEq U] [Nonempty U]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Ω]
  {pre : Earlier T} {L : Mat T} {X Y H K : Mat (B × T × A)}
  {m k n N R : ℕ} {ε η : ℝ}

def arrange (e : U ≃ T) (Z : Mat T) : Mat U := Z.submatrix e e

omit [Fintype T] [DecidableEq T] [Nonempty T] [Fintype U] [DecidableEq U] [Nonempty U] in
lemma reverse (e : U ≃ T) (Z : Mat T) : arrange e.symm (arrange e Z) = Z := by
  ext i j
  simp [arrange]

omit [Fintype T] [DecidableEq T] [Nonempty T] [Fintype U] [DecidableEq U] [Nonempty U] in
lemma injective (e : U ≃ T) : Function.Injective (arrange e) :=
  Function.LeftInverse.injective (reverse e)

omit [Fintype T] [DecidableEq T] [Nonempty T] [Fintype U] [DecidableEq U] [Nonempty U] in
lemma arrange_pos (e : U ≃ T) (Z : Mat T) :
    (arrange e Z).PosSemidef ↔ Z.PosSemidef := Matrix.posSemidef_submatrix_equiv e

omit [Fintype T] [Nonempty T] [Fintype U] [Nonempty U] in
lemma arrange_one (e : U ≃ T) : arrange e 1 = 1 := Matrix.submatrix_one_equiv e

omit [DecidableEq T] [Nonempty T] [DecidableEq U] [Nonempty U] in
lemma arrange_trace (e : U ≃ T) (Z : Mat T) : (arrange e Z).trace = Z.trace :=
  e.sum_comp (fun i => Z i i)

omit [DecidableEq T] [Nonempty T] [DecidableEq U] [Nonempty U] in
lemma arrange_rp (e : U ≃ T) (Z W : Mat T) :
    rp (arrange e Z) (arrange e W) = rp Z W := by
  rw [rp,rp,arrange,arrange,Matrix.submatrix_mul_equiv]
  exact congrArg Complex.re (arrange_trace e _)

omit [Fintype T] [DecidableEq T] [Nonempty T] [Fintype U] [DecidableEq U] [Nonempty U] in
lemma arrange_sum (e : U ≃ T) (H : Ω → Mat T) :
    arrange e (∑ i, H i) = ∑ i, arrange e (H i) := by
  ext i j
  simp only [arrange,submatrix_apply,Matrix.sum_apply]

end QuantumLearning.Reset.FinitePorts

#print axioms QuantumLearning.Reset.FinitePorts.reverse
#print axioms QuantumLearning.Reset.FinitePorts.injective
#print axioms QuantumLearning.Reset.FinitePorts.arrange_pos
#print axioms QuantumLearning.Reset.FinitePorts.arrange_one
#print axioms QuantumLearning.Reset.FinitePorts.arrange_trace
#print axioms QuantumLearning.Reset.FinitePorts.arrange_rp
#print axioms QuantumLearning.Reset.FinitePorts.arrange_sum
