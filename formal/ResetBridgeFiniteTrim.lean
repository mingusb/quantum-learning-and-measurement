import ResetBridgeFiniteIsometry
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

def core : List Port → List Port
  | [] => []
  | a :: p => if Fintype.card a.output = 1 then core p else a :: p

lemma core_suffix (p : List Port) :
    ∃ d, p = d ++ core p ∧ ∀ a ∈ d, Fintype.card a.output = 1 := by
  induction p with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a p ih =>
    rw [core]
    split
    · rename_i h
      obtain ⟨d,hd,he⟩ := ih
      exact ⟨a :: d,congrArg (a :: ·) hd,by simpa using And.intro h he⟩
    · exact ⟨[],rfl,by simp⟩

lemma core_head (ho : outputDim p ≠ 0) :
    core p = [] ∨ ∃ a q, core p = a :: q ∧ 2 ≤ Fintype.card a.output := by
  induction p with
  | nil => exact Or.inl rfl
  | cons a p ih =>
    change Fintype.card a.output * outputDim p ≠ 0 at ho
    obtain ⟨h,h'⟩ := mul_ne_zero_iff.mp ho
    rw [core]
    split
    · exact ih h'
    · exact Or.inr ⟨_,_,rfl,by omega⟩

structure Trimming (p q : List Port) where
  fullIn : inputDim p ≠ 0
  fullOut : outputDim p ≠ 0
  coreIn : inputDim q ≠ 0
  coreOut : outputDim q ≠ 0
  extend : Sq q ℂ → Sq p ℂ
  restrict : Sq p ℂ → Sq q ℂ
  extend_cont : Continuous extend
  restrict_cont : Continuous restrict
  extend_valid : ∀ X, Physical q X → Physical p (extend X)
  restrict_valid : ∀ X, Physical p X → Physical q (restrict X)
  left : ∀ X, restrict (extend X) = X
  right : ∀ X, Physical p X → extend (restrict X) = X
  exact_dist : ∀ X Y, Physical q X → Physical q Y →
    tAll (portSpace p) 1 (extend X) (extend Y) = tAll (portSpace q) 1 X Y

lemma Trimming.forecast {Z W : Sq q ℂ} (h : Trimming p q) (hz : Physical q Z) (hw : Physical q W) :
    Forecast p (h.extend Z) (h.extend W) ε ↔ Forecast q Z W ε := by
  have := populated h.fullIn h.fullOut
  have := populated h.coreIn h.coreOut
  rw [forecast_iff (h.extend_valid _ hz) (h.extend_valid _ hw),forecast_iff hz hw,
    h.exact_dist _ _ hz hw]

end QuantumLearning.Reset.FinitePorts

#print axioms QuantumLearning.Reset.FinitePorts.core_suffix
#print axioms QuantumLearning.Reset.FinitePorts.core_head
#print axioms QuantumLearning.Reset.FinitePorts.Trimming.forecast
