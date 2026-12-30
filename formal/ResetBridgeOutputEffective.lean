import ResetBridgeOutputChannelComparison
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

theorem single_call (F : Operation (n × n) (b × a)) :
    (Slot.Complete F ∧ ∀ Z : Mat (n × n), Channel Z → Valid (F Z)) ↔
    ∃ S : Simulator n a b, Fintype.card S.R ≤ Fintype.card n * Fintype.card a ∧
      S.transform = F ∧ ∀ (m : ℕ) (U V : Mat n), S.install m U V = F (choiOp (pureGate m U V)) := by
  constructor
  · rintro ⟨hc,hp⟩
    have hn : Slot.Preserves F := fun Z hz => ((Slot.valid_iff _).mp (hp Z hz)).2
    obtain ⟨S,hr,_,he⟩ := Slot.machine hc hn
    exact ⟨S,hr,he,fun m U V => by rw [← he,S.linear]; rfl⟩
  rintro ⟨S,_,rfl,_⟩
  exact ⟨Slot.machine_complete S,fun _ => S.physical⟩

theorem thin_simulator (S : Simulator n a b) :
    ∃ T : Simulator n a b, Fintype.card T.R ≤ Fintype.card n * Fintype.card a ∧
      T.transform = S.transform ∧ ∀ m U, T.install m U = S.install m U := by
  obtain ⟨T,hr,he,hi⟩ := (single_call _).mp ⟨Slot.machine_complete S,fun _ => S.physical⟩
  exact ⟨T,hr,he,fun m U => funext fun V => (hi m U V).trans (S.linear _)⟩

theorem thin_state (S : Simulator n Unit b) :
    ∃ T : Simulator n Unit b, Fintype.card T.R ≤ Fintype.card n ∧
      ∀ m U, source ∘ T.install m U = source ∘ S.install m U := by
  obtain ⟨T,hr,_,hi⟩ := thin_simulator S
  rw [Fintype.card_unit,mul_one] at hr
  exact ⟨T,hr,fun m U => by rw [hi]⟩

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.single_call
#print axioms QuantumLearning.Reset.Output.thin_simulator
#print axioms QuantumLearning.Reset.Output.thin_state
