import ParityGateProtocol

/-!
# A normalized pure input and its two actual gate calls
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

abbrev Col (A : Type) := Matrix A Unit ℂ
abbrev Flag := Fin 4
abbrev Mem := D × Flag
abbrev Joint := D × Mem
abbrev Read := Bool × Joint

variable {A B L : Type} [Fintype A] [Fintype B] [Fintype L] [DecidableEq L]

def put (w : ℂ) (v : Col A) : Mat A := w • (v * vᴴ)

omit [Fintype B] in
lemma after_map (K : Matrix B A ℂ) (w : ℂ) (x : Col A) :
    K * put w x * Kᴴ = put w (K*x) := by
  simp only [put,Matrix.conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_smul,Matrix.smul_mul]

def applyGate (U : G) (v : Col (D × L)) := (U ⊗ₖ (1:Mat L)) * v

lemma applyGate_val (U : G) (v : Col (D × L)) (d : D) (i : L) (j : Unit) :
    applyGate U v (d,i) j = ∑ a, U d a * v (a,i) j := by
  simp [applyGate,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,Matrix.one_apply]

theorem after_gate (U : G) (w : ℂ) (x : Col (D × L)) :
    onRegister (pureChoi (wire U)) (put w x) = put w (applyGate U x) := by
  ext ⟨r,i⟩ ⟨t,j⟩
  simp only [onRegister,Matrix.of_apply,put,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_apply,Fintype.sum_unique,Matrix.conjTranspose_apply,pureChoi,
    cross_apply,wire,applyGate_val,star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

def beam (R : Col Port) (V : Matrix Joint Port ℂ) (k : Label) :=
  applyGate (pair k).2 (V * applyGate (pair k).1 R)

def mark (K : Matrix Unit Joint ℂ) (x : Col Joint) :=
  ((K*x)*(K*x)ᴴ) () ()

lemma mark_scalar (K : Matrix Unit Joint ℂ) (x : Col Joint) (w : ℂ) :
    K * put w x * Kᴴ = (w*mark K x) • (1:Mat Unit) := by
  rw [after_map]
  ext i j
  cases i; cases j
  simp [put,mark]

def response (K : Read → Matrix Unit Joint ℂ) (v : Col Joint) :=
  ∑ r, (bitSign r.1:ℂ)*mark (K r) v

end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.after_map
#print axioms QuantumLearning.SwitchParity.applyGate_val
#print axioms QuantumLearning.SwitchParity.after_gate
#print axioms QuantumLearning.SwitchParity.mark_scalar
