import ResetBridgeOutputEquator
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

theorem axis_vectors :
    equator (echoTwoAxis (-1)) = ((Real.sqrt 2 : ℂ)⁻¹) • (sigmaX - sigmaY) ∧
    equator (echoTwoAxis 1) = ((Real.sqrt 2 : ℂ)⁻¹) • (sigmaX + sigmaY) := by
  have h : (Real.sqrt 2 : ℂ)⁻¹ = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    exact_mod_cast (show (Real.sqrt 2)⁻¹ = (Real.sqrt 2 / 2 : ℝ) by
      apply inv_eq_of_mul_eq_one_right; rw [← _root_.mul_div_assoc,hs]; norm_num)
  rw [equator_pauli,equator_pauli,h]
  simp [echoTwoAxis,smul_add,sub_eq_add_neg]

theorem two_axes (m : ℕ) (t : ℝ) :
    let u := ((m / 2 : ℕ) : ℝ) * t
    echoTwo m (turn echoPauliZ t) =
      turn (((Real.sqrt 2 : ℂ)⁻¹) • (sigmaX - sigmaY)) u *
      turn (((Real.sqrt 2 : ℂ)⁻¹) • (sigmaX + sigmaY)) u := by
  dsimp only
  rw [pauli_z,echoTwo,equator_turn (echoTwoAxis_norm (Or.inl rfl)),
    equator_turn (echoTwoAxis_norm (Or.inr rfl)),axis_vectors.1,axis_vectors.2]

theorem two_expand (u : ℝ) :
    let y := Real.sin u ^ 2
    echoTwoMatrix u = ((1-y:ℝ):ℂ) • (1:Mat Qubit) +
      (((Real.sqrt 2 * Real.sin u * Real.cos u : ℝ) : ℂ) * Complex.I) • sigmaX -
      ((y:ℂ) * Complex.I) • echoPauliZ := by
  have h : Real.cos u ^ 2 = 1 - Real.sin u ^ 2 := by linarith [Real.cos_sq_add_sin_sq u]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [echoTwoMatrix,echoPauliZ,sigmaX,h,-Complex.ofReal_pow,-Complex.ofReal_sin,-Complex.ofReal_cos]

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.axis_vectors
#print axioms QuantumLearning.Reset.Output.two_axes
#print axioms QuantumLearning.Reset.Output.two_expand
