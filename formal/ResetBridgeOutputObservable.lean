import ResetBridgeOutputStatistic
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
open _root_.Phase.Certification
variable {P Q : Mat (Qubit × Qubit)}

theorem statistic_channel (hp : Channel P) (hq : Channel Q) :
    ‖statistic (echoTwoPlus P) - statistic (echoTwoPlus Q)‖ ≤ 2 * echoHalfDiamond P Q := by
  have hx := (echoTwoPlus_psd hp.1).isHermitian
  have hy := (echoTwoPlus_psd hq.1).isHermitian
  obtain ⟨z,_,hu,he⟩ := equator_optimal (hx.sub hy)
  have hv : echoPlus.PosSemidef := plus_outer ▸ outer_positive plus
  have ht : echoPlus.trace = 1 := by
    rw [← plus_outer,outer_normal,plus_unit,one_pow,Complex.ofReal_one]
  have hi : echoPlus * echoPlus = echoPlus := by
    ext i j
    norm_num [echoPlus,Matrix.mul_apply,Fin.sum_univ_two]
  have hh := diamond_test P Q hv ht hi (X := echoPlus) (by rw [hv.isHermitian.eq,hi]) hu.le
  rw [plus_apply,plus_apply,← Matrix.trace_sub,← Matrix.mul_sub,he,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    Matrix.sub_apply,_root_.mul_sub] at hh
  unfold statistic
  linarith only [hh]

theorem statistic_axis (m : ℕ) (t : ℝ) :
    let y := Real.sin (((m/2:ℕ):ℝ)*t)^2
    statistic (echoPlusOut (echoTwo m (turn echoPauliZ t))) =
      1 - 2 * (y:ℂ)^2 - 2 * Complex.I * (y:ℂ) * (1-y) := by
  rw [pauli_z]
  change echoStateObs _ = _
  rw [echoTwo_observable]
  apply Complex.ext <;> simp [echoC,-Complex.ofReal_sin,pow_two]

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.statistic_channel
#print axioms QuantumLearning.Reset.Output.statistic_axis
