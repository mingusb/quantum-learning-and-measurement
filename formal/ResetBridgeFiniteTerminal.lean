import ResetBridgeFiniteRate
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

def pad (a : Port) (Z : Sq p ℂ) : Sq (a :: p) ℂ :=
  carry a.output (carry a.input Z)

def trimOne {a : Port} (o : a.output) (i : a.input)
    (H : Sq (a :: p) ℂ) : Sq p ℂ := principal i (principal o H)

lemma trim_pad (o : a.output) (i : a.input) (Z : Sq p ℂ) :
    trimOne o i (pad a Z) = Z := by
  rw [trimOne,pad,principal_carry,principal_carry]

lemma continuous_trim (o : a.output) (i : a.input) :
    Continuous (trimOne (p := p) o i) :=
  (continuous_principal i).comp (continuous_principal o)

lemma continuous_pad (a : Port) : Continuous (pad (p := p) a) :=
  (continuous_carry _ _).comp (continuous_carry _ _)

lemma pad_valid (a : Port) (hz : Phase.proc (portSpace p) Z) :
    Phase.proc (portSpace (a :: p)) (pad a Z) :=
  Reuse.Compete.carry_step hz a.input a.output

omit [Fintype T] [DecidableEq T] [Nonempty T] [Nonempty U] in
lemma singleton_output (ho : Fintype.card U = 1) (H : Mat (U × T)) :
    carry U (CombFactor.traceOut H) = H := by
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp ho
  ext ⟨x,i⟩ ⟨y,j⟩
  rw [Subsingleton.elim x (default : U),Subsingleton.elim y (default : U)]
  simp [carry,CombFactor.traceOut]

lemma terminal (hi : Fintype.card a.input ≠ 0) (ho : Fintype.card a.output = 1)
    (hh : Phase.proc (portSpace (a :: p)) H') :
    ∃ Z, Phase.proc (portSpace p) Z ∧ pad a Z = H' := by
  obtain ⟨W,hw,he⟩ := portPrefix hi (by omega) hh
  rw [ho,Nat.cast_one,one_smul] at he
  exact ⟨W,hw,by rw [pad,← he,singleton_output ho]⟩

lemma terminal_trim (o : a.output) (i : a.input) (ho : Fintype.card a.output = 1)
    (hh : Phase.proc (portSpace (a :: p)) H') :
    Phase.proc (portSpace p) (trimOne o i H') ∧ pad a (trimOne o i H') = H' := by
  have : Nonempty a.input := ⟨i⟩
  obtain ⟨Z,hz,rfl⟩ := terminal Fintype.card_pos.ne' ho hh
  rw [trim_pad]
  exact ⟨hz,rfl⟩

end QuantumLearning.Reset.FinitePorts

#print axioms QuantumLearning.Reset.FinitePorts.trim_pad
#print axioms QuantumLearning.Reset.FinitePorts.continuous_trim
#print axioms QuantumLearning.Reset.FinitePorts.continuous_pad
#print axioms QuantumLearning.Reset.FinitePorts.pad_valid
#print axioms QuantumLearning.Reset.FinitePorts.terminal
#print axioms QuantumLearning.Reset.FinitePorts.terminal_trim
