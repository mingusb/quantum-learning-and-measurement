import GateTetraLadder

/-!
# Amplitudes of a laboratory wire at the input and output of a call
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

def pull (f : ListSpace n → ListSpace n) : Mat (ListSpace n) :=
  (1 : Mat (ListSpace n)).submatrix f id

lemma pull_both (f g : ListSpace n → ListSpace n) (A : Mat (ListSpace n)) :
    pull f * A * (pull g)ᴴ = A.submatrix f g := by
  classical
  ext u v
  simp [pull,Matrix.mul_apply,Matrix.one_apply]

lemma through_port {Z : Fin n → Mat Space} {X : Fin n → Mat Port}
    (h : ∀ j, preceding (Z j) (X j)) (s : Stage (n:=n)) (i : Fin n) (k : Bool)
    (hi : s i = beforeCall k) (a b : D) :
    (∑ r : D, pull (attach i k r a) * logbook Z X (Function.update s i (afterCall k)) *
      (pull (attach i k r b))ᴴ) = if a = b then logbook Z X s else 0 := by
  ext u v
  simp only [pull_both,Matrix.sum_apply,submatrix_apply]
  rw [next_call h _ _ _ hi]
  by_cases hab : a=b <;> simp [Matrix.one_apply,hab]

def lane (a : D) (W : Matrix (D × L) (ListSpace n) ℂ) : Matrix L (ListSpace n) ℂ :=
  W.submatrix (Prod.mk a) id

def connect (i : Fin n) (k : Bool) (W : Matrix (D × L) (ListSpace n) ℂ) :
    Matrix (D × L) (ListSpace n) ℂ :=
  Matrix.of fun r j => (∑ a, lane a W * pull (attach i k r.1 a)) r.2 j

omit [Fintype L] in
lemma lane_connect (i : Fin n) (k : Bool) (W : Matrix (D × L) (ListSpace n) ℂ) (r : D) :
    lane r (connect i k W) = ∑ a, lane a W * pull (attach i k r a) := by
  ext u v
  rfl

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.pull_both
#print axioms QuantumLearning.GateTetra.through_port
#print axioms QuantumLearning.GateTetra.lane_connect

