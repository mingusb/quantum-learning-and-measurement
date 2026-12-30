import ResetBridgeFiniteIndex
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
variable {e : (history p) ≃ T}

omit [Fintype T] [DecidableEq T] [Nonempty T]

def incoming (a : Port) (e : history p ≃ T) :
    a.input × history p ≃ T × a.input :=
  (Equiv.prodComm _ _).trans (e.prodCongr (Equiv.refl _))

def last (a : Port) (e : history p ≃ T) :
    history (a :: p) ≃ a.output × T × a.input :=
  (Equiv.refl a.output.basis).prodCongr (incoming a e)

def previous (a : Port) (e : history p ≃ T) :
    history (a :: p) ≃ (T × a.input) × a.output :=
  (last a e).trans (Equiv.prodComm _ _)

lemma last_trace (a : Port) (e : history p ≃ T)
    (X : Mat (a.output × T × a.input)) :
    CombFactor.traceOut (arrange (last a e) X) =
      arrange (incoming a e) (Block.Last.traceOut X) := rfl

lemma previous_trace (a : Port) (e : history p ≃ T)
    (X : Mat ((T × a.input) × a.output)) :
    CombFactor.traceOut (arrange (previous a e) X) =
      arrange (incoming a e) (Block.Last.discard X) := rfl

lemma input_copy (a : Port) (e : history p ≃ T) (Z : Mat T) (r : ℂ) :
    arrange (incoming a e) (r • (Z ⊗ₖ (1:Mat a.input))) =
      r • carry a.input (arrange e Z) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  change r * (Z (e u) (e v) * (1:Mat a.input) i j) =
    r * ((1:Mat a.input) i j * Z (e u) (e v))
  rw [mul_comm (Z _ _)]

lemma input_iff (a : Port) (e : history p ≃ T) (Z : Mat T) (r : ℂ)
    (W : Mat (T × a.input)) :
    W = r • (Z ⊗ₖ (1:Mat a.input)) ↔
      arrange (incoming a e) W = r • carry a.input (arrange e Z) := by
  rw [← input_copy]
  exact (injective _).eq_iff.symm

end QuantumLearning.Reset.FinitePorts

#print axioms QuantumLearning.Reset.FinitePorts.last_trace
#print axioms QuantumLearning.Reset.FinitePorts.previous_trace
#print axioms QuantumLearning.Reset.FinitePorts.input_copy
#print axioms QuantumLearning.Reset.FinitePorts.input_iff
