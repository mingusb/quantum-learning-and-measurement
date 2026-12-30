import ResetBridgeOutputPauliZ
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Phase _root_.Phase.UnitaryMemory _root_.Phase.Operations
  _root_.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
open _root_.Phase.Radius QuantumLearning.Block.Lower
variable {C T : Mat (b × a)} {U V : Mat n} {k j : ℕ} {δ ε : ℝ}
open _root_.Phase.Metrology
open NormedSpace
variable {X Y : Mat Qubit} {u t v : ℝ} {z : ℂ}

def sigmaX : Mat Qubit := !![0,1;1,0]

def sigmaY : Mat Qubit := !![0,-Complex.I;Complex.I,0]

def equator (z : ℂ) : Mat Qubit := !![0,conj z;z,0]

theorem equator_pauli (z : ℂ) : equator z = (z.re : ℂ) • sigmaX + (z.im : ℂ) • sigmaY := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [equator,sigmaX,sigmaY,Complex.ext_iff]

theorem equator_hermitian (z : ℂ) : (equator z).IsHermitian := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [equator]

theorem equator_basis (z : ℂ) :
    echoBasis z * echoPauliZ * (echoBasis z)ᴴ = equator z := by
  rw [echoBasis,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.star_def,Complex.conj_ofReal,← sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_two] <;>
    norm_num [equator,echoPauliZ] <;> ring

theorem equator_turn (hz : ‖z‖ = 1) (k : ℕ) (t : ℝ) :
    echoGroup k z (echoZ t) = turn (equator z) ((k:ℝ)*t) := by
  rw [echoGroup,echoZ_pow,← pauli_z,← equator_basis z,turn_conj _ (echoBasis_unitary hz)]

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.equator_pauli
#print axioms QuantumLearning.Reset.Output.equator_hermitian
#print axioms QuantumLearning.Reset.Output.equator_basis
#print axioms QuantumLearning.Reset.Output.equator_turn
