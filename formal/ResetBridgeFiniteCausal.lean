import ResetBridgeFinitePort
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.FinitePorts
open QuantumLearning.CombFactor QuantumLearning.Block.Last CalibrationDecisions

variable {p : List Port} {a : Port} {T U A B Ω : Type}
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype U] [DecidableEq U] [Nonempty U]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Ω]
  {pre : Earlier T} {L : Mat T} {X Y H K : Mat (B × T × A)}
  {m k n N R : ℕ} {ε η : ℝ}

lemma causal_succ {Z : Sq (a :: p) ℂ} :
    Ports.Causal (a :: p) Z ↔
      Z.PosSemidef ∧ ∃ W, Ports.Causal p W ∧
      CombFactor.traceOut Z = (Fintype.card a.output : ℂ) • carry a.input W := by
  constructor
  · intro h
    cases h with
    | add h₁ h₂ h₃ => exact ⟨h₂, _, h₁, h₃⟩
  · rintro ⟨h₂, _, h₁, h₃⟩
    exact .add h₁ h₂ h₃

def Prefix (pre : Earlier T) (e : history p ≃ T) : Prop :=
  ∀ Z : Mat T, pre.Valid Z ↔ Ports.Causal p (arrange e Z)

lemma Prefix.next {e : history p ≃ T} (h : Prefix pre e)
    (a : Port) [Nonempty a.input] [Nonempty a.output] :
    Prefix (pre.turn a.input a.output) (previous a e) := by
  intro Z
  rw [Earlier.Valid, causal_succ, previous_trace, arrange_pos, Matrix.nonneg_iff_posSemidef]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨W,hw,he⟩
    exact ⟨_,(h W).mp hw,(input_iff a e W _ _).mp he⟩
  · rintro ⟨W,hw,he⟩
    refine ⟨arrange e.symm W,(h _).mpr ?_,(input_iff a e _ _ _).mpr ?_⟩
    · rwa [show arrange e (arrange e.symm W) = W from reverse e.symm W]
    · rwa [show arrange e (arrange e.symm W) = W from reverse e.symm W]

lemma Prefix.last_iff {e : history p ≃ T} (h : Prefix pre e)
    (a : Port) (Z : Mat (a.output × T × a.input)) :
    pre.Deterministic Z ↔ Ports.Causal (a :: p) (arrange (last a e) Z) := by
  rw [Earlier.Deterministic, causal_succ, last_trace, arrange_pos,
    Matrix.nonneg_iff_posSemidef]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨W,hw,he⟩
    exact ⟨_,(h W).mp hw,(input_iff a e W _ _).mp he⟩
  · rintro ⟨W,hw,he⟩
    refine ⟨arrange e.symm W,(h _).mpr ?_,(input_iff a e _ _ _).mpr ?_⟩
    · rwa [show arrange e (arrange e.symm W) = W from reverse e.symm W]
    · rwa [show arrange e (arrange e.symm W) = W from reverse e.symm W]

end QuantumLearning.Reset.FinitePorts

#print axioms QuantumLearning.Reset.FinitePorts.causal_succ
#print axioms QuantumLearning.Reset.FinitePorts.Prefix.next
#print axioms QuantumLearning.Reset.FinitePorts.Prefix.last_iff
