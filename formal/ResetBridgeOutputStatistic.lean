import ResetBridgeOutputDetection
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

def statistic (X : Mat Qubit) : ℂ := 2 * X 0 1

theorem statistic_bound (hx : X.IsHermitian) :
    ‖statistic X‖ ≤ traceNorm X := by
  obtain ⟨z,_,hu,he⟩ := equator_optimal hx
  have h := witness_trace X (channel_iso_norm hu)
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at h
  exact h

theorem statistic_disk (hx : X.PosSemidef) (ht : X.trace = 1) :
    ‖statistic X‖ ≤ 1 := by
  have h := statistic_bound hx.isHermitian
  rwa [traceNorm,CFC.abs_of_nonneg _ hx.nonneg,ht,Complex.one_re] at h

theorem statistic_distance (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    ‖statistic X - statistic Y‖ ≤ 2 * (traceNorm (X-Y)/2) := by
  rw [statistic,statistic,← _root_.mul_sub,← Matrix.sub_apply,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact statistic_bound (hx.sub hy)

theorem plus_apply (P : Mat (Qubit × Qubit)) :
    unitAmpApply P echoPlus = echoTwoPlus P := by
  ext i j
  simp [unitAmpApply,echoPlus,echoTwoPlus_apply,Fin.sum_univ_two]
  ring

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.statistic_bound
#print axioms QuantumLearning.Reset.Output.statistic_disk
#print axioms QuantumLearning.Reset.Output.statistic_distance
#print axioms QuantumLearning.Reset.Output.plus_apply
