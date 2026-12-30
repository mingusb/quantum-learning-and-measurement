import LearnBridgeDensityOutput
import LearnBridgeStrongRadon
import LearnBridgeGaussian

/-!
# A classical outcome space with a finite quantum register
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexOrder Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Cq
open QuantumLearning.Block (Mat)
open QuantumLearning.Block.Lower (pairL pair_sub pair_sub_left traceNorm)
open QuantumLearning.Block.Learn (norm_le_trace)
open Density (Ix chart density)
open Probe (Op)
open Readout (Detector reduced)
open Setting (send)

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {s : Set Ω} {ν : Measure Y}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]

structure State (Ω I : Type) [MeasurableSpace Ω] [Fintype I] [DecidableEq I] where
  op : VectorMeasure Ω (Mat I)
  positive : ∀ s, MeasurableSet s → 0 ≤ op s

namespace State
variable (P : State Ω I)

def weight (s : Set Ω) := (P.op s).trace.re

def total := P.weight Set.univ

theorem bound (hs : MeasurableSet s) : ‖P.op s‖ ≤ P.weight s :=
  norm_le_trace (P.positive s hs)

theorem weight_pos (hs : MeasurableSet s) : 0 ≤ P.weight s :=
  (norm_nonneg _).trans (P.bound hs)

theorem weight_pair (s : Set Ω) : P.weight s = pairL 1 (P.op s) :=
  (Density.pair_one _).symm

theorem add {f : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (f n))
    (hd : Pairwise (Function.onFun Disjoint f)) :
    HasSum (fun i => P.weight (f i)) (P.weight (⋃ i, f i)) := by
  simp_rw [weight_pair]
  exact (P.op.m_iUnion hm hd).mapL (pairL 1)

def law : Measure Ω :=
  Measure.ofMeasurable (fun s _ => ENNReal.ofReal (P.weight s))
    (by rw [weight,P.op.empty,Matrix.trace_zero,Complex.zero_re,ENNReal.ofReal_zero])
    (by
      intro f hm hd
      have h := P.add hm hd
      rw [← h.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun i => P.weight_pos (hm i)) h.summable])

theorem law_apply (hs : MeasurableSet s) : P.law s = ENNReal.ofReal (P.weight s) :=
  Measure.ofMeasurable_apply _ hs

instance : IsFiniteMeasure P.law where
  measure_univ_lt_top := by rw [law_apply _ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top

theorem real (hs : MeasurableSet s) : P.law.real s = P.weight s := by
  rw [Measure.real,law_apply _ hs,ENNReal.toReal_ofReal (P.weight_pos hs)]

theorem weight_bound (hs : MeasurableSet s) : P.weight s ≤ P.total := by
  rw [total,← P.real hs,← P.real MeasurableSet.univ]
  exact measureReal_mono (Set.subset_univ s)

theorem absolutely (hs : MeasurableSet s) (hz : P.law s = 0) : P.op s = 0 := by
  have h := P.bound hs
  rw [← P.real hs,Measure.real,hz,ENNReal.toReal_zero] at h
  exact norm_le_zero_iff.mp h

def point (ω : Ω) (A : Mat I) (ha : 0 ≤ A) : State Ω I where
  op := VectorMeasure.dirac ω A
  positive s hs := by
    by_cases h : ω ∈ s
    · rwa [VectorMeasure.dirac_apply_of_mem hs h]
    rw [VectorMeasure.dirac_apply_of_notMem h]

theorem point_total (ω : Ω) (A : Mat I) (ha : 0 ≤ A) :
    (point ω A ha).total = A.trace.re := by
  rw [total,weight,point]
  rw [VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ ω)]

#print axioms real
#print axioms absolutely
#print axioms point_total

end State
end Cq
end QuantumLearning.Control
