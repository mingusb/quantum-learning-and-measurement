import ParityGateColumns

/-!
# Bell basis and normalized input used by the ordered strategy
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

def pauli (j : Flag) : G := ![1,X,Y,Z] j
def bell (A : G) : Col Port := Matrix.of fun i _ => τ * A i.1 i.2
def bellBasis : Matrix Port Flag ℂ := Matrix.of fun i j => bell (pauli j) i ()

lemma tau_self : τ*τ = 1/2 := by rw [← sq,tau_square]

lemma bell_complete : bellBasis * bellBasisᴴ = 1 := by
  ext ⟨r,s⟩ ⟨u,v⟩
  fin_cases r <;> fin_cases s <;> fin_cases u <;> fin_cases v <;>
    norm_num [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,
      bellBasis,bell,pauli,X,Y,Z,Matrix.one_apply,tau_self,tau_square]

lemma bell_ortho : bellBasisᴴ * bellBasis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
      bellBasis,bell,pauli,X,Y,Z,Matrix.one_apply,tau_self,tau_square]

lemma bell_start : (bell 1)ᴴ * bell 1 = 1 := by
  ext i j
  cases i; cases j
  norm_num [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    Fin.sum_univ_two,bell,Matrix.one_apply,tau_self,tau_square]

lemma first_action (A : G) : applyGate A (bell 1) = bell A := by
  ext ⟨r,s⟩ j
  rw [applyGate_val]
  simp [bell,Matrix.one_apply,mul_comm]

def unitCol {A : Type} [DecidableEq A] (a : A) : Col A :=
  Matrix.of fun x _ => if x=a then 1 else 0

lemma mul_unitCol {A B : Type} [Fintype A] [DecidableEq A] (M : Matrix B A ℂ)
    (a : A) (u : B) (k : Unit) : (M * unitCol a) u k = M u a := by
  simp [Matrix.mul_apply,unitCol]

lemma bell_coordinate (i : Flag) : bellBasisᴴ * bell (pauli i) = unitCol i := by
  have he : bell (pauli i) = bellBasis * unitCol i := by
    ext u k
    rw [mul_unitCol]
    rfl
  rw [he,← Matrix.mul_assoc,bell_ortho,Matrix.one_mul]

end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.tau_self
#print axioms QuantumLearning.SwitchParity.bell_complete
#print axioms QuantumLearning.SwitchParity.bell_ortho
#print axioms QuantumLearning.SwitchParity.bell_start
#print axioms QuantumLearning.SwitchParity.first_action
#print axioms QuantumLearning.SwitchParity.mul_unitCol
#print axioms QuantumLearning.SwitchParity.bell_coordinate
