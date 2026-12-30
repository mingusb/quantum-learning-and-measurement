import ResetBridgeOutputPrepare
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

variable {η : ι → Type} [∀ i, Fintype (η i)]
omit [DecidableEq a] [DecidableEq d] [DecidableEq h] [DecidableEq b] [Fintype b]
  [DecidableEq n] [Fintype n] in
theorem prepare_step (L : Action n d h ι) (T : κ → Matrix d a ℂ)
    (F : ∀ i, Paths n h b (η i) m) (Q : Fin (m+1) → Mat n) (X : Mat a) :
    channelMap (prepend (prepare L T) (fun i => F i.2) Q) X =
      channelMap (prepend L F Q) (channelMap T X) := by
  simp only [channelMap,Fintype.sum_sigma,Fintype.sum_prod_type,Matrix.mul_sum,Matrix.sum_mul,
    prepend,prepare,launch,LinearMap.coe_mk,AddHom.coe_mk,conjTranspose_mul,Matrix.mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_comm]

omit [DecidableEq b] in
theorem Layout.prepared {R : Paths n d b ω m} (hr : Layout n b cap R)
    {T : κ → Matrix d a ℂ} (ht : ∑ i, (T i)ᴴ * T i = 1) :
    ∃ (ι : Type) (_ : Fintype ι) (B : Paths n a b ι m), Layout n b cap B ∧
      ∀ Q X, decode (result B Q) X = decode (result R Q) (channelMap T X) := by
  cases hr with
  | @finish _ _ _ _ _ _ L hl =>
    refine ⟨_,_,_,.finish (prepare_stage hl ht),fun Q X => ?_⟩
    rw [decode_paths,decode_paths]
    exact prepare_map L T _ X
  | @step cap d h ι _ _ _ _ _ η _ m L F hd hl hf =>
    refine ⟨_,_,_,.step hd (prepare_stage hl ht) (fun i => hf i.2),fun Q X => ?_⟩
    rw [decode_paths,decode_paths]
    exact prepare_step L T F Q X

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.prepare_step
#print axioms QuantumLearning.Reset.Output.Layout.prepared
