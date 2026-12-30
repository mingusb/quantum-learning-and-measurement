import ResetBridgeOutputNormalMass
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
variable {ξ δ : W → Type} [∀ y, Fintype (ξ y)] [∀ y, Fintype (δ y)]
  [∀ y, DecidableEq (δ y)] [∀ y, Nonempty (δ y)]

def continueAt (P : ∀ y, Action n a (δ y) (ξ y))
    (F : ∀ y, Schedule n (δ y) b m) (Q : Fin (m+1) → Mat n) (y : W) :=
  link (P y) (Q 0) (F y (Fin.tail Q))

theorem varying_finish [Nonempty a] [Nonempty n] {P : ∀ y, Action n a b (ξ y)}
    (hp : Normal (∫ y, key (P y) ∂μ))
    (hi : ∀ V, AEStronglyMeasurable (fun y => terminal (P y) V) μ) :
    Broad n b cap (m := 1) (a := a) (fun Q => ∫ y, terminal (P y) (Q 0) ∂μ) := by
  let K y := conform (P y)
  have hk : Density μ K := by
    constructor
    · simp only [K,conform_key]
      exact Normal.integrable hp
    simp only [K,conform_key]
    exact @hp
  refine .finish hk (fun V => hk.end_mass V ?_) ?_
  · simpa only [K,conform_terminal] using hi V
  intro Q
  simp only [K,conform_terminal]

theorem varying_step [Nonempty a] [Nonempty n] {P : ∀ y, Action n a (δ y) (ξ y)}
    {F : ∀ y, Schedule n (δ y) b m}
    (hd : ∀ y, Fintype.card (δ y) ≤ cap 0)
    (hp : Normal (∫ y, key (P y) ∂μ))
    (hf : ∀ y, Broad n b (next cap) (F y))
    (hi : ∀ Q, AEStronglyMeasurable (continueAt P F Q) μ) :
    Broad n b cap (fun Q => ∫ y, continueAt P F Q y ∂μ) := by
  choose K T he ht hl using fun y => widen (P y) (hf y) (hd y)
  have hk : Density μ K := by
    constructor
    · simp only [he]
      exact Normal.integrable hp
    simp only [he]
    exact @hp
  have hu : follow K T = continueAt P F := by
    funext Q y
    exact hl y _ _
  rw [← hu]
  exact measured_step (by rw [Fintype.card_fin]) hk ht (by rw [hu]; exact hi)

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.varying_finish
#print axioms QuantumLearning.Reset.Output.varying_step
