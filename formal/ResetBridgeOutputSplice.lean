import ResetBridgeOutputIntegrable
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

def splice (C : Mat (d × a)) (T : Mat (b × d)) : Mat (b × a) :=
  Matrix.of fun i j => ∑ k, ∑ l, C (k,i.2) (l,j.2) * T (i.1,k) (j.1,l)

omit [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b] [DecidableEq d] in
theorem splice_continuous :
    Continuous (fun x : Mat (d × a) × Mat (b × d) => splice x.1 x.2) := by
  refine continuous_matrix fun i j => ?_
  simp only [splice,of_apply]
  fun_prop

omit [Fintype b] [DecidableEq b] [DecidableEq d] [Fintype n] [DecidableEq n] in
theorem splice_eq (L : Action n a d ι) (V : Mat n) (T : Mat (b × d)) :
    splice (terminal L V) T = link L V T := by
  rw [terminal,← picture_apply]
  ext i j
  simp only [splice,link,picture,of_apply,LinearMap.comp_apply,decode,LinearMap.coe_mk,AddHom.coe_mk,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.submatrix_apply]

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.splice_continuous
#print axioms QuantumLearning.Reset.Output.splice_eq
