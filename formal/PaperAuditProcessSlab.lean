import GateTetraReaderPanel

/-!
# Positive process tests on a finite alphabet
-/

noncomputable section
namespace QuantumLearning.ProcessReading

open _root_.Phase Matrix Set Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {V : Submodule ℝ (Mat D)}

/-- Positive effects with normalization only after the guesses are summed. -/
def test (V : Submodule ℝ (Mat D)) (F : L → Mat D) : Prop :=
  (∀ i, (F i).PosSemidef) ∧ tester V (∑ i, F i)

/-- A label carries its prior weight inside its matrix. -/
def score (A F : L → Mat D) := ∑ i, rp (A i) (F i)

def values (V : Submodule ℝ (Mat D)) (A : L → Mat D) : Set ℝ :=
  {u | ∃ F, test V F ∧ u = score A F}

/-- A homogeneous form of the constraint on the total effect. -/
def slab (L : Type) [Fintype L] (V : Submodule ℝ (Mat D)) :
    Submodule ℝ (Mat (D × L)) where
  carrier := {T | ∀ P, proc V P →
    (∑ i, rp P (T.blockDiag i)) = ∑ i, rp 1 (T.blockDiag i)}
  zero_mem' := by simp
  add_mem' := by
    intro S T hs ht P hp
    simp only [blockDiag_add, Pi.add_apply, rp_add, sum_add_distrib, hs P hp, ht P hp]
  smul_mem' := by
    intro c T ht P hp
    simp only [blockDiag_smul, Pi.smul_apply, rp_smul, ← mul_sum, ht P hp]

#print axioms test
#print axioms slab
end QuantumLearning.ProcessReading
