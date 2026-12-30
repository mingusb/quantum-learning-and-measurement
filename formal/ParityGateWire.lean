import ParityGateLadder

/-!
# Passing a laboratory wire through either temporal slot
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

variable {n : ℕ} {c : ℂ}

variable {L M : Type} [Fintype L] [Fintype M]

def pull (f : ListSpace n → ListSpace n) : Mat (ListSpace n) :=
  (1 : Mat (ListSpace n)).submatrix f id

lemma pull_both (f g : ListSpace n → ListSpace n) (A : Mat (ListSpace n)) :
    pull f * A * (pull g)ᴴ = A.submatrix f g := by
  classical
  ext u v
  simp [pull,Matrix.mul_apply,Matrix.one_apply]

lemma through_port {Z : Fin n → Mat Space} {X : Fin n → Mat Port}
    (h : ∀ j, preceding c (Z j) (X j)) (s : Stage (n:=n)) (i : Fin n) (k : Bool)
    (hi : s i = beforeCall k) (a b : D) :
    (∑ r : D, pull (attach i k r a) * logbook c Z X (Function.update s i (afterCall k)) *
      (pull (attach i k r b))ᴴ) = if a = b then logbook c Z X s else 0 := by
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

end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.pull_both
#print axioms QuantumLearning.SwitchParity.through_port
#print axioms QuantumLearning.SwitchParity.lane_connect

