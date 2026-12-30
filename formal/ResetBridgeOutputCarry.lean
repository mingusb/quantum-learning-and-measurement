import ResetBridgeOutputPacking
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

def carry (L : Action n a d ι) (U : Matrix h d ℂ) : Action n a h ι := fun i =>
  { toFun := fun V => U * L i V
    map_add' := by intro V Z; rw [map_add,Matrix.mul_add]
    map_smul' := by intro c V; rw [map_smul,Matrix.mul_smul]; rfl }

omit [Fintype n] [Fintype a] [DecidableEq a] [Fintype h] [DecidableEq h] [Fintype ι]
  [DecidableEq d] in
theorem wire_carry (L : Action n a d ι) (U : Matrix h d ℂ) (i : ι) :
    wire (carry L U) i = U * wire L i := rfl

omit [Fintype n] [Fintype a] [DecidableEq a] [DecidableEq h] in
theorem carry_key (L : Action n a d ι) {U : Matrix h d ℂ} (hu : Uᴴ * U = 1) :
    key (carry L U) = key L := by
  rw [key,key]
  exact Finset.sum_congr rfl fun i _ => by
    rw [wire_carry,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul]

omit [DecidableEq d] [DecidableEq h] [DecidableEq a] [Fintype h] [DecidableEq n]
  [Fintype n] in
theorem carry_map (L : Action n a d ι) (U : Matrix h d ℂ) (V : Mat n) (X : Mat a) :
    channelMap (fun i => carry L U i V) X =
      U * channelMap (fun i => L i V) X * Uᴴ := by
  simp only [channelMap,Matrix.mul_sum,Matrix.sum_mul,carry,LinearMap.coe_mk,AddHom.coe_mk,
    conjTranspose_mul,Matrix.mul_assoc]

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.wire_carry
#print axioms QuantumLearning.Reset.Output.carry_key
#print axioms QuantumLearning.Reset.Output.carry_map
