import ResetBridgeOutputFeedbackRadius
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
open _root_.Phase.Metrology

theorem common_experiment (hm : 2 ≤ m) :
    ∃ (F : Operation (Slots m Qubit) (Qubit × Qubit))
      (G : Operation (Slots m Qubit) Qubit),
      Slot.Experiment F ∧ Slot.StateExperiment G ∧
      (∀ V, Slot.original G V = echoTwoPlus (Slot.original F V)) ∧
      ∀ (k : ℕ) (δ : ℝ), 0 < k → 0 ≤ δ →
        (∀ S : Simulator Qubit Unit Qubit, ∃ V, Around 1 δ V ∧
          stateScale m k δ / 38880 ≤ traceNorm (copies k (source (S.install m 1 V)) -
            copies k (Slot.original G V)) / 2) ∧
        (∀ S : Simulator Qubit Qubit Qubit, ∃ V, Around 1 δ V ∧
          channelScale m k δ / 38880 ≤
            distance (many k (S.install m 1 V)) (many k (Slot.original F V))) := by
  obtain ⟨K,hk,ht,hl⟩ := common_lower hm
  obtain ⟨hf,hc⟩ := channel_test hk
  obtain ⟨hg,hs⟩ := state_test ht
  refine ⟨_,_,hf,hg,?_,?_⟩
  · rw [hs,hc]
    exact plus_output K
  rw [hc,hs]
  exact hl

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.common_experiment
