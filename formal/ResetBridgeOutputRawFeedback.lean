import ResetBridgeOutputSplice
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

namespace Raw
variable [Nonempty n] [Nonempty a] (M : Raw W n a d)
  {F : W → Schedule n d b m}

omit [Fintype b] [DecidableEq b] in
theorem measurable (hf : ∀ Q, AEStronglyMeasurable (fun y => F y Q) M.law.reference)
    (Q : Fin (m+1) → Mat n) :
    AEStronglyMeasurable (follow M.row F Q) M.law.reference := by
  have hl := (M.terminal_mass (Q 0)).aestronglyMeasurable
  have ht := splice_continuous.comp_aestronglyMeasurable (hl.prodMk (hf (Fin.tail Q)))
  simp only [splice_eq] at ht
  exact ht

def assemble (F : W → Schedule n d b m) : Schedule n a b (m+1) :=
  fun Q => ∫ y, follow M.row F Q y ∂M.law.reference

theorem step (hd : Fintype.card d ≤ cap 0)
    (hf : ∀ y, Broad n b (next cap) (F y))
    (hm : ∀ Q, AEStronglyMeasurable (fun y => F y Q) M.law.reference) :
    Broad n b cap (M.assemble F) :=
  measured_step hd M.density hf (M.measurable hm)

theorem finite (hd : Fintype.card d ≤ cap 0)
    (hf : ∀ y, Broad n b (next cap) (F y))
    (hm : ∀ Q, AEStronglyMeasurable (fun y => F y Q) M.law.reference) :
    ∃ (ω : Type) (_ : Fintype ω) (R : Paths n a b ω (m+1)), Layout n b cap R ∧
      result R = M.assemble F := (M.step hd hf hm).finite

end Raw

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.Raw.measurable
#print axioms QuantumLearning.Reset.Output.Raw.step
#print axioms QuantumLearning.Reset.Output.Raw.finite
