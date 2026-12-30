import ResetBridgeOutputThreshold
import BlockCubature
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

abbrev Entry (n a : Type) := n × n × a

def wire (L : Action n a b ι) (i : ι) : Matrix b (Entry n a) ℂ :=
  Matrix.of fun z u => L i (unitWire (u.1,u.2.1)) z u.2.2

def key (L : Action n a b ι) : Mat (Entry n a) := ∑ i, (wire L i)ᴴ * wire L i

def read (V : Mat n) (G : Mat (Entry n a)) : Mat a :=
  (channelEmbed V)ᴴ * G * channelEmbed V

omit [DecidableEq b] [Fintype b] [Fintype ι] in
theorem wire_apply (L : Action n a b ι) (i : ι) (V : Mat n) :
    wire L i * channelEmbed V = L i V := by
  ext z x
  have he := Matrix.ext_iff.mpr (linear_expansion (L i) V) z x
  rw [← he]
  simp [Matrix.sum_apply,Matrix.mul_apply,wire,channelEmbed,Fintype.sum_prod_type,
    choiKet,mul_comm]

omit [DecidableEq b] in
theorem read_key (L : Action n a b ι) (V : Mat n) :
    read V (key L) = ∑ i, (L i V)ᴴ * L i V := by
  rw [read,key,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_assoc,← conjTranspose_mul,Matrix.mul_assoc,wire_apply]

omit [DecidableEq n] in
theorem read_sum (Z : Mat n) (w : ι → ℝ) (G : ι → Mat (Entry n a)) :
    read Z (∑ i, w i • G i) = ∑ i, w i • read Z (G i) := by
  simp only [read,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.wire_apply
#print axioms QuantumLearning.Reset.Output.read_key
#print axioms QuantumLearning.Reset.Output.read_sum
