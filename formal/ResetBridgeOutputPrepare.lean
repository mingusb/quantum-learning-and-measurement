import ResetBridgeOutputRawFeedback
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

def prepare (L : Action n d b ι) (T : κ → Matrix d a ℂ) : Action n a b (κ × ι) :=
  fun i => launch L (T i.1) i.2

omit [DecidableEq b] in
theorem prepare_stage {L : Action n d b ι} (hl : Stage L)
    {T : κ → Matrix d a ℂ} (ht : ∑ i, (T i)ᴴ * T i = 1) :
    Stage (prepare L T) := by
  intro ζ _ Z c hz
  rw [← ht,Finset.smul_sum]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := sum_through (T i) (fun t : ζ × ι => L t.2 (Z t.1))
    (c := c) (by rw [Fintype.sum_prod_type]; exact hl _ _ hz)
  rwa [Fintype.sum_prod_type] at he

omit [DecidableEq a] [DecidableEq d] [DecidableEq b] [Fintype b] [DecidableEq n]
  [Fintype n] in
theorem prepare_map (L : Action n d b ι) (T : κ → Matrix d a ℂ) (V : Mat n) (X : Mat a) :
    channelMap (fun i => prepare L T i V) X =
      channelMap (fun i => L i V) (channelMap T X) := by
  simp only [channelMap,Fintype.sum_prod_type,Matrix.mul_sum,Matrix.sum_mul,
    prepare,launch,LinearMap.coe_mk,AddHom.coe_mk,conjTranspose_mul,Matrix.mul_assoc]
  exact Finset.sum_comm

omit [DecidableEq b] [Fintype b] [DecidableEq n] [Fintype n] in
theorem decode_paths (R : Paths n a b ω m) (Q : Fin m → Mat n) (X : Mat a) :
    decode (result R Q) X = channelMap (R Q) X := by
  rw [result,← picture_apply,decode_picture]
  rfl

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.prepare_stage
#print axioms QuantumLearning.Reset.Output.prepare_map
#print axioms QuantumLearning.Reset.Output.decode_paths
