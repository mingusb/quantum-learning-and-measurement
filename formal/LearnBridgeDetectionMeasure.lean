import LearnBridgeArchiveRate
import LearnBridgeStrongRadon

/-!
# Trace-dominated positive vector measure from a general detector
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open Info ProductTest
variable {N k batches : ℕ} {p q δ ε : ℝ} {O : Type}

variable {d : Option BinaryDevice} {B : BinaryDevice}
  {f : I → O → ℝ} {K : Line → I → ℝ}

open Bands Spectrum Wick
open scoped Classical

variable {i : ι} {z z' : Line}

namespace Archive
open QuantumLearning.Control.Feedback (Instrument)
open QuantumLearning.Control.Readout (state effect state_one state_effect)
open QuantumLearning.Control.Feedback (measurable_positive)
open QuantumLearning.Control.Readout (Detector sqrt_effect)
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {Y : Type} [MeasurableSpace Y] (A : Detector Y H F) (D : Setting H G)
    [FiniteDimensional ℂ H] [Nontrivial H]

def vector : VectorMeasure Y (Op H) where
  measureOf' s := if MeasurableSet s then effect (A.branch s) else 0
  empty' := by simp [A.empty]
  not_measurable' _ h := ite_eq_right h
  m_iUnion' f hm hd := by
    simpa only [hm,MeasurableSet.iUnion hm,↓reduceIte] using A.additive f hm hd

omit [Nontrivial H] [FiniteDimensional ℂ H] in
theorem vector_eq {s : Set Y} (hs : MeasurableSet s) :
    vector A s = effect (A.branch s) := ite_eq_left hs

omit [Nontrivial H] [FiniteDimensional ℂ H] in
theorem vector_positive (s : Set Y) (hs : MeasurableSet s) : 0 ≤ vector A s := by
  rw [vector_eq A hs]
  exact (A.branch s).isPositive_adjoint_comp_self.nonneg

omit [Nontrivial H] in
theorem trace_zero (s : Set Y) (hs : MeasurableSet s) (hz : A.traceMeasure s = 0) :
    vector A s = 0 := by
  rw [A.trace_apply hs,ENNReal.ofReal_eq_zero] at hz
  have ht := (Detector.opNorm_trace (stdOrthonormalBasis ℂ H) (A.branch s)).trans hz
  have hq := norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (A.branch s)])
    (norm_nonneg (A.branch s)))
  rw [vector_eq A hs,hq]
  simp [effect]

theorem trace_ne : A.traceMeasure Set.univ ≠ 0 := by
  intro hz
  have ht := trace_zero A Set.univ MeasurableSet.univ hz
  rw [vector_eq A MeasurableSet.univ,A.total] at ht
  exact one_ne_zero ht

def control : Measure Y := (A.traceMeasure Set.univ)⁻¹ • A.traceMeasure

instance control_prob : IsProbabilityMeasure (control A) where
  measure_univ := by
    rw [control,smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel (trace_ne A) (measure_ne_top _ _)]

omit [Nontrivial H] in
theorem absolutely (s : Set Y) (hs : MeasurableSet s) (hz : control A s = 0) :
    vector A s = 0 := by
  rw [control,smul_apply,smul_eq_mul,mul_eq_zero] at hz
  exact trace_zero A s hs (hz.resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)))

#print axioms vector_positive
#print axioms trace_ne
#print axioms absolutely

end Archive
end Lines
end QuantumLearning.Stationary
