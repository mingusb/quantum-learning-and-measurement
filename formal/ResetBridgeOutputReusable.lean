import ResetBridgeOutputEffective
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

theorem state_design {F : Operation (Slots m n) b} (hf : Slot.StateExperiment F)
    (hm : 0 < m) (hu : Uᴴ * U = 1) :
    ∃ S : Simulator n Unit b, Fintype.card S.R ≤ Fintype.card n ∧
      Radius.Matches U (source ∘ S.install m U) (Slot.original F) ∧
      ∀ (k : ℕ) (δ : ℝ) (V : Mat n), Vᴴ * V = 1 → ‖V - U‖ ≤ δ →
      traceNorm (copies k (source (S.install m U V)) - copies k (Slot.original F V)) / 2 ≤
        3/2 * stateScale m k δ := by
  obtain ⟨T,ht,hb⟩ := hf.radius hm hu
  obtain ⟨S,hr,he⟩ := thin_state T
  refine ⟨S,hr,by rw [he]; exact ht,fun k δ V hv hd => ?_⟩
  rw [show source (S.install m U V) = source (T.install m U V) from congrFun (he m U) V]
  exact hb _ _ _ hv hd

theorem channel_design [Nonempty b] {F : Operation (Slots m n) (b × a)}
    (hf : Slot.Experiment F) (hm : 0 < m) (hu : Uᴴ * U = 1) :
    ∃ S : Simulator n a b, Fintype.card S.R ≤ Fintype.card n * Fintype.card a ∧
      Radius.Matches U (S.install m U) (Slot.original F) ∧
      ∀ (k : ℕ) (δ : ℝ) (V : Mat n), Vᴴ * V = 1 → ‖V - U‖ ≤ δ →
        distance (many k (S.install m U V)) (many k (Slot.original F V)) ≤
          3/2 * channelScale m k δ ∧
        ∀ (d h : Type) [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h]
          (X : Mat d) (P Q : Mat h),
          Adaptive (S.install m U V) (Slot.original F V) k X X P Q →
          traceNorm (P-Q) / 2 ≤ (3/2 * channelScale m k δ) * traceNorm X := by
  obtain ⟨T,ht,hb⟩ := adaptive_radius hf hm hu
  obtain ⟨S,hr,_,he⟩ := thin_simulator T
  exact ⟨S,hr,by rw [he]; exact ht,by rw [he]; exact hb⟩

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.state_design
#print axioms QuantumLearning.Reset.Output.channel_design
