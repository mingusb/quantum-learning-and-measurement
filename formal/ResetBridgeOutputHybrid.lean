import ResetBridgeOutputRecordHybrid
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
open _root_.Phase.Radius QuantumLearning.Block.Lower
variable {C T : Mat (b × a)} {U V : Mat n} {k j : ℕ} {δ ε : ℝ}
variable {W : Type} [MeasurableSpace W] {μ : Measure W}
  {δW : W → Type} [∀ y, Fintype (δW y)] [∀ y, DecidableEq (δW y)]
  {O : ∀ y, StopBridge.Operation d (δW y)}
open Testing.Diamond

inductive Adaptive (C T : Mat (b × a)) :
    {d h : Type} → [Fintype d] → [DecidableEq d] → [Fintype h] → [DecidableEq h] →
      ℕ → Mat d → Mat d → Mat h → Mat h → Prop where
  | finish {d : Type} [Fintype d] [DecidableEq d] {X Y : Mat d} (k : ℕ) :
      Adaptive C T k X Y X Y
  | segment {d h e : Type} [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h]
      [Fintype e] [DecidableEq e] {j k : ℕ} {X Y : Mat d} {P Q : Mat h}
      {F G : Mat d → Mat e}
      (run : Network C T j F G) (tail : Adaptive C T k (F X) (G Y) P Q) :
      Adaptive C T (j+k) X Y P Q
  | record {d h W : Type} [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h]
      [MeasurableSpace W] {μ : Measure W} {δW : W → Type} [∀ y, Fintype (δW y)]
      [∀ y, DecidableEq (δW y)] {O : ∀ y, StopBridge.Operation d (δW y)}
      {X Y : Mat d} {k : ℕ} {F G : W → Mat h}
      (op : Reuse.Records.Density μ O) (left : AEStronglyMeasurable F μ)
      (right : AEStronglyMeasurable G μ)
      (tail : ∀ y, Adaptive C T k ((O y).push X) ((O y).push Y) (F y) (G y)) :
      Adaptive C T k X Y (∫ y, F y ∂μ) (∫ y, G y ∂μ)

variable {X Y : Mat d} {P Q : Mat h}

theorem Adaptive.hybrid (h : Adaptive C T k X Y P Q) (hc : Valid C) (ht : Valid T)
    (he : 0 ≤ ε) (hu : Uniform C T ε) :
    traceNorm P ≤ traceNorm X ∧ traceNorm Q ≤ traceNorm Y ∧
      traceNorm (P-Q) ≤ traceNorm (X-Y) + (2 * k * ε) * traceNorm X := by
  induction h with
  | @finish d _ _ X Y k =>
    exact ⟨le_rfl,le_rfl,le_add_of_nonneg_right
      (mul_nonneg (by positivity) (norm_nonneg' _))⟩
  | @segment d h e _ _ _ _ _ _ j k X Y P Q F G run tail ih =>
    obtain ⟨hf,hg⟩ := run.stable hc ht
    refine ⟨ih.1.trans (hf.1 X),ih.2.1.trans (hg.1 Y),?_⟩
    have hs := mul_le_mul_of_nonneg_left (hf.1 X)
      (show 0 ≤ 2 * (k:ℝ) * ε by positivity)
    rw [Nat.cast_add]
    linarith only [ih.2.2,hs,run.hybrid hc ht he hu X,hg.2 X Y,triangle (F X) (G X) (G Y)]
  | record op left right tail ih => exact record_bound op (by positivity) left right ih

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.Adaptive.hybrid
