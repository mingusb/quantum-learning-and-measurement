import ResetBridgeOutputDominate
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

theorem integrate_bound {μ : Measure W} {G : W → Mat (Entry n a)} (hg : Integrable G μ)
    {T : W → Mat (b × a)} (ht : AEStronglyMeasurable T μ) {c : ℝ} {V : Mat n}
    (hb : ∀ y, ‖T y‖ ≤ c * (read V (G y)).trace.re) : Integrable T μ := by
  have hi := (cost V).toContinuousLinearMap.integrable_comp hg
  refine (hi.const_mul c).mono' ht (Filter.Eventually.of_forall ?_)
  exact hb

variable {J : W → Action n a d ι} {F : W → Schedule n d b m}

omit [IsProbabilityMeasure μ] in
theorem Density.branch (hj : Density μ J) (hf : ∀ y, Broad n b (next cap) (F y))
    (Q : Fin (m+1) → Mat n) (ht : AEStronglyMeasurable (follow J F Q) μ) :
    Integrable (follow J F Q) μ :=
  integrate_bound hj.mass ht fun y => link_bound (J y) (Q 0) (hf y) (Fin.tail Q)

theorem measured_step (hd : Fintype.card d ≤ cap 0) (hp : Density μ J)
    (hf : ∀ y, Broad n b (next cap) (F y))
    (hm : ∀ Q, AEStronglyMeasurable (follow J F Q) μ) :
    Broad n b cap (fun Q => ∫ y, follow J F Q y ∂μ) :=
  .step hd hp hf (fun Q => hp.branch hf Q (hm Q)) (fun _ => rfl)

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.integrate_bound
#print axioms QuantumLearning.Reset.Output.Density.branch
#print axioms QuantumLearning.Reset.Output.measured_step
