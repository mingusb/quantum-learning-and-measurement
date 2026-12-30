import ResetBridgeFiniteRemove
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
variable {e : history p ≃ B × T × A}
open MeasureTheory Block.Learn
variable {I : Type} [MeasurableSpace I] {t : ℕ}
  {Z W : Sq p ℂ}
variable {q : List Port} {H' K' : Sq (a :: p) ℂ}
  {i : a.input} {o : a.output}

inductive Before {q : List Port} (d : CombFactor.Circuit q) :
    {p : List Port} → CombFactor.Circuit p → Prop
  | same : Before d d
  | next {p : List Port} {c : CombFactor.Circuit p} (a : Port) (U : Gate a p)
      (ha : Fintype.card a.output = 1) (h : Before d c) :
      Before d (.add a c U)

def Literal (h : Trimming p q) : Prop :=
  ∀ c : CombFactor.Circuit p, ∃ d : CombFactor.Circuit q, Before d c ∧
    ∀ z, c.ValidAt z → d.ValidAt z ∧ h.restrict (c.scaled z) = d.scaled z

lemma scaled_tail (c : CombFactor.Circuit p) (U : Gate a p)
    (ha : Fintype.card a.output = 1) (z : ℂ) (hc : (CombFactor.Circuit.add a c U).ValidAt z) :
    (CombFactor.Circuit.add a c U).scaled z = pad a (c.scaled z) := by
  rw [← singleton_output ha (T := a.input × history p)
    ((CombFactor.Circuit.add a c U).scaled z)]
  change carry a.output (CombFactor.traceOut (((Fintype.card a.output * outputDim p : ℕ) : ℂ) •
    (assemble (c.amplitude z) (U z) * (assemble (c.amplitude z) (U z))ᴴ))) = _
  rw [traceOut_smul,assemble_causal _ _ hc.2,ha,one_mul,pad,CombFactor.Circuit.scaled,
    carry_smul,carry_smul,carry_smul]

lemma Literal.adjoin {h : Trimming p q} (hl : Literal h) (o : a.output) (i : a.input)
    (ha : Fintype.card a.output = 1)
    (hi : inputDim (a :: p) ≠ 0) (ho : outputDim (a :: p) ≠ 0) :
    Literal (h.adjoin o i ha hi ho) := by
  intro c
  cases c with
  | add a c U =>
    obtain ⟨d,hd,hc⟩ := hl c
    refine ⟨d,.next _ _ ha hd,?_⟩
    intro z hz
    refine ⟨(hc z hz.1).1,?_⟩
    change h.restrict (trimOne o i ((CombFactor.Circuit.add _ c U).scaled z)) = _
    rw [scaled_tail c U ha z hz,trim_pad]
    exact (hc z hz.1).2

end QuantumLearning.Reset.FinitePorts

#print axioms QuantumLearning.Reset.FinitePorts.scaled_tail
#print axioms QuantumLearning.Reset.FinitePorts.Literal.adjoin
