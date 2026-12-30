import ResetBridgeOutputWiden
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
variable {R : Paths n a b ω m} {Q : Fin m → Mat n}
variable {cap : ℕ → ℕ}
variable {W : Type} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
  {L : Action n a b ι} {P : W → Action n a b ι}
open Reuse.Records

omit [IsProbabilityMeasure μ] in
theorem Normal.integrable [Nonempty a] [Nonempty n] {G : W → Mat (Entry n a)}
    (h : Normal (∫ y, G y ∂μ)) : Integrable G μ := by
  by_contra he
  have ht := Normal.trace h
  rw [integral_undef he,trace_zero] at ht
  exact (mul_ne_zero (by positivity) (by positivity)) ht.symm

omit [IsProbabilityMeasure μ] [DecidableEq b] in
theorem Density.live [Nonempty a] [Nonempty n] (hp : Density μ P) : Nonempty b := by
  by_contra he
  let _ := not_nonempty_iff.mp he
  have hz (y : W) : key (P y) = 0 := by
    ext i j
    simp [key,Matrix.sum_apply,Matrix.mul_apply]
  have ht := Normal.trace hp.normal
  simp only [hz,integral_zero,trace_zero] at ht
  exact (mul_ne_zero (by positivity) (by positivity)) ht.symm

omit [IsProbabilityMeasure μ] in
theorem Density.end_mass (hp : Density μ P) (V : Mat n)
    (hm : AEStronglyMeasurable (fun y => terminal (P y) V) μ) :
    Integrable (fun y => terminal (P y) V) μ := by
  refine integrate_bound hp.mass hm (V := V) (c := 1) fun y => ?_
  rw [one_mul,read_key]
  rw [← output_trace]
  exact Block.Learn.norm_le_trace (output_positive _).nonneg

theorem conform_terminal (L : Action n a b ι) (V : Mat n) :
    terminal (conform L) V = terminal L V := by
  rw [terminal,terminal,← picture_apply,← picture_apply]
  exact congrArg picture (LinearMap.ext (conform_map L V))

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.Normal.integrable
#print axioms QuantumLearning.Reset.Output.Density.live
#print axioms QuantumLearning.Reset.Output.Density.end_mass
#print axioms QuantumLearning.Reset.Output.conform_terminal
