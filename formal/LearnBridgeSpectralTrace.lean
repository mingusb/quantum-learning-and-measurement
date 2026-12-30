import LearnBridgeSpectrum
import LearnBridgeStrongRadon

/-!
# The trace reference of an arbitrary positive matrix-valued spectral law
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

open Control.Readout Control.Feedback
open Control.Probe (Op)
variable {B : Op (Fiber ι)} {A : Set ℝ}

def trace (ι : Type) [Fintype ι] : Op (Fiber ι) →L[ℝ] ℝ :=
  ∑ i, state (EuclideanSpace.basisFun ι ℂ i)

theorem trace_sqrt (h : 0 ≤ B) :
    trace ι B = ∑ i, ‖CFC.sqrt B (EuclideanSpace.basisFun ι ℂ i)‖^2 := by
  rw [trace,sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [← state_effect,sqrt_effect h]

theorem trace_pos (h : 0 ≤ B) : 0 ≤ trace ι B := by
  rw [trace_sqrt h]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem trace_zero (h : 0 ≤ B) (hz : trace ι B = 0) : B = 0 := by
  rw [trace_sqrt h] at hz
  have hh := (Detector.opNorm_trace (EuclideanSpace.basisFun ι ℂ) (CFC.sqrt B)).trans_eq hz
  have he : CFC.sqrt B = 0 := norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _))
  rw [← sqrt_effect h,he]
  simp [effect]

structure MatrixLaw (ι : Type) [Fintype ι] (M : ℝ) where
  μ : VectorMeasure ℝ (Op (Fiber ι))
  positive : ∀ A, MeasurableSet A → 0 ≤ μ A
  budget : trace ι (μ Set.univ) ≤ M

namespace MatrixLaw

variable (P : MatrixLaw ι M)

def ν : Measure ℝ :=
  Measure.ofMeasurable (fun A _ => ENNReal.ofReal (trace ι (P.μ A)))
    (by rw [P.μ.empty,map_zero,ENNReal.ofReal_zero])
    (by
      intro f hm hd
      have h := (P.μ.m_iUnion hm hd).mapL (trace ι)
      rw [← h.tsum_eq,ENNReal.ofReal_tsum_of_nonneg
        (fun i => trace_pos (P.positive _ (hm i))) h.summable])

theorem ν_apply (hA : MeasurableSet A) : P.ν A = ENNReal.ofReal (trace ι (P.μ A)) :=
  Measure.ofMeasurable_apply _ hA

instance finite : IsFiniteMeasure P.ν where
  measure_univ_lt_top := by rw [P.ν_apply MeasurableSet.univ]; exact ENNReal.ofReal_lt_top

theorem ν_real (hA : MeasurableSet A) : P.ν.real A = trace ι (P.μ A) := by
  rw [Measure.real,P.ν_apply hA,ENNReal.toReal_ofReal (trace_pos (P.positive _ hA))]

theorem absolutely (A : Set ℝ) (hA : MeasurableSet A) (hz : P.ν A = 0) : P.μ A = 0 := by
  apply trace_zero (P.positive _ hA)
  rw [← P.ν_real hA,Measure.real,hz,ENNReal.toReal_zero]

#print axioms trace_sqrt
#print axioms ν_real
#print axioms absolutely

end MatrixLaw
end QuantumLearning.Stationary
