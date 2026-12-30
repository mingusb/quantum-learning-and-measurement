import ResetBridgeFiniteCausal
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

lemma causal_zero {Z : Sq [] ℂ} :
    Ports.Causal [] Z ↔ Z = 1 := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .start

theorem earlier (p : List Port) (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (_ : Nonempty T)
      (pre : Earlier T) (e : history p ≃ T), Prefix pre e := by
  induction p with
  | nil =>
    refine ⟨PUnit, inferInstance, inferInstance, inferInstance, .nil, Equiv.refl _, ?_⟩
    intro Z
    rw [Earlier.Valid, causal_zero]
    rfl
  | cons a p ih =>
    change Fintype.card a.input * inputDim p ≠ 0 at hi
    change Fintype.card a.output * outputDim p ≠ 0 at ho
    obtain ⟨ha,hp⟩ := mul_ne_zero_iff.mp hi
    obtain ⟨hb,hp'⟩ := mul_ne_zero_iff.mp ho
    have : Nonempty a.input := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero ha)
    have : Nonempty a.output := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hb)
    obtain ⟨T, _, _, _, pre, e, h⟩ := ih hp hp'
    exact ⟨(T × a.input) × a.output, inferInstance, inferInstance, inferInstance,
      pre.turn a.input a.output, previous a e, h.next a⟩

def Corresponds (pre : Earlier T) (e : history p ≃ B × T × A) : Prop :=
  ∀ X : Mat (B × T × A), pre.Deterministic X ↔ proc (portSpace p) (arrange e X)

lemma Prefix.last_corresponds {e : history p ≃ T} (h : Prefix pre e)
    {a : Port} (hi : inputDim (a :: p) ≠ 0) (ho : outputDim (a :: p) ≠ 0) :
    Corresponds pre (last a e) := fun X =>
  (h.last_iff a X).trans (Ports.Causal.iff_affine hi ho)

end QuantumLearning.Reset.FinitePorts

#print axioms QuantumLearning.Reset.FinitePorts.earlier
#print axioms QuantumLearning.Reset.FinitePorts.Prefix.last_corresponds
