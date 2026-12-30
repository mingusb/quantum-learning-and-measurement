import ResetBridgeOutputHang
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

inductive Broad (n b : Type) [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b] :
    (cap : ℕ → ℕ) → {a : Type} → [Fintype a] → [DecidableEq a] → {m : ℕ} →
      Schedule n a b m → Prop where
  | finish {cap : ℕ → ℕ} {a W ι : Type} [Fintype a] [DecidableEq a] [Fintype ι]
      [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
      {P : W → Action n a b ι} {S : Schedule n a b 1}
      (hp : Density μ P)
      (hi : ∀ V, Integrable (fun y => terminal (P y) V) μ)
      (he : ∀ Q, S Q = ∫ y, terminal (P y) (Q 0) ∂μ) :
      Broad n b cap S
  | step {cap : ℕ → ℕ} {a d W ι : Type} [Fintype a] [DecidableEq a] [Fintype d] [DecidableEq d]
      [Fintype ι] [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ] {m : ℕ}
      {P : W → Action n a d ι} {F : W → Schedule n d b m} {S : Schedule n a b (m+1)}
      (hd : Fintype.card d ≤ cap 0) (hp : Density μ P)
      (hf : ∀ y, Broad n b (next cap) (F y))
      (hi : ∀ Q, Integrable (follow P F Q) μ)
      (he : ∀ Q, S Q = ∫ y, follow P F Q y ∂μ) :
      Broad n b cap S

variable {S : Schedule n a b m}

theorem Broad.positive (hs : Broad n b cap S) : 0 < m := by
  cases hs <;> exact Nat.succ_pos _

theorem Broad.one {S : Schedule n a b 1} (hp : Density μ P)
    (hi : ∀ V, Integrable (fun y => terminal (P y) V) μ)
    (he : ∀ Q, S Q = ∫ y, terminal (P y) (Q 0) ∂μ)
    (z : κ → Fin 1 → Mat n) (cap : ℕ → ℕ) :
    ∃ (ω : Type) (_ : Fintype ω) (R : Paths n a b ω 1), Layout n b cap R ∧
      ∀ i, result R (z i) = S (z i) := by
  let g := fun y i => terminal (P y) (z i 0)
  obtain ⟨k,x,w,hw,hl,hg⟩ := hp.cubature (g := g) fun i => hi _
  refine ⟨_,_,last _,.finish hl,fun i => ?_⟩
  exact (terminal_sample P x hw (z i 0)).trans ((hg i).trans (he _).symm)

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.Broad.positive
#print axioms QuantumLearning.Reset.Output.Broad.one
