import ResetBridgeFiniteStability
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
open scoped Classical
open MeasureTheory
variable {δ : ℝ} {Y' : I → Sq p ℂ}
open scoped ENNReal
variable {s : Set I} {u : I → Ω}

structure JointMeasure (p : List Port) (n : ℕ) (I : Type) [MeasurableSpace I] where
  op : VectorMeasure I (Mat (Fin n → history p))
  positive : ∀ s, MeasurableSet s → (op s).PosSemidef
  total : _root_.Phase.normalized (portSpace p) (op Set.univ)

namespace JointMeasure

variable (J : JointMeasure p n I)

def law (Z : Sq p ℂ) (hz : Physical p Z) : Measure I :=
  let X := _root_.Phase.copies n Z
  Measure.ofMeasurable (fun s _ => ENNReal.ofReal (rp X (J.op s)))
    (by simp [J.op.empty,rp])
    (by
      intro f hm hd
      have h := (J.op.m_iUnion hm hd).mapL (pairMap X).toContinuousLinearMap
      have he : HasSum (fun i => rp X (J.op (f i))) (rp X (J.op (⋃ i, f i))) := h
      rw [← he.tsum_eq,ENNReal.ofReal_tsum_of_nonneg
        (fun i => rp_nonneg (copies_psd n hz.proc.1) (J.positive _ (hm i))) he.summable])

theorem value (hz : Physical p Z) (hs : MeasurableSet s) :
    J.law Z hz s = ENNReal.ofReal (rp (_root_.Phase.copies n Z) (J.op s)) :=
  by rw [law]; exact Measure.ofMeasurable_apply _ hs

instance probability (hz : Physical p Z) : IsProbabilityMeasure (J.law Z hz) where
  measure_univ := by
    rw [J.value hz MeasurableSet.univ,rp_comm,rp,_root_.Phase.copies,
      J.total _ (fun _ => hz.proc),Complex.one_re, ENNReal.ofReal_one]

theorem result (hz : Physical p Z) (hs : MeasurableSet s) :
    (J.law Z hz).real s = rp (J.op s) (_root_.Phase.copies n Z) := by
  rw [measureReal_def, J.value hz hs, ENNReal.toReal_ofReal
    (rp_nonneg (copies_psd n hz.proc.1) (J.positive _ hs)),rp_comm]

end JointMeasure

end QuantumLearning.Reset.FinitePorts

#print axioms QuantumLearning.Reset.FinitePorts.JointMeasure.value
#print axioms QuantumLearning.Reset.FinitePorts.JointMeasure.probability
#print axioms QuantumLearning.Reset.FinitePorts.JointMeasure.result
