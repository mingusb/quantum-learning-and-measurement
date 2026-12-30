import ResetBridgeOutputAction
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

omit [DecidableEq a] [Fintype a] in
theorem units_mass (n : Type) [Fintype n] [DecidableEq n] :
    ∑ u : n × n, (unitWire u)ᴴ * unitWire u = (Fintype.card n : ℂ) • (1 : Mat n) := by
  rw [Fintype.sum_prod_type]
  ext x y
  by_cases he : x = y <;>
    simp [Matrix.sum_apply,unitWire,Matrix.single_apply,ite_and,he]

theorem units_read (G : Mat (Entry n a)) (u : n × n) (x y : a) :
    read (unitWire u) G x y = G (u.1,u.2,x) (u.1,u.2,y) := by
  simp [read,channelEmbed,Matrix.mul_apply,unitWire,Matrix.single_apply,ite_and,
    Fintype.sum_prod_type]

theorem Normal.trace {G : Mat (Entry n a)} (hg : Normal G) :
    G.trace = (Fintype.card n : ℂ) * Fintype.card a := by
  have h := hg unitWire _ (units_mass n)
  have ht := congrArg Matrix.trace h
  rw [trace_sum,trace_smul,trace_one,smul_eq_mul] at ht
  rw [← ht]
  simp only [Matrix.trace,diag_apply,units_read,Fintype.sum_prod_type]

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.units_mass
#print axioms QuantumLearning.Reset.Output.units_read
#print axioms QuantumLearning.Reset.Output.Normal.trace
