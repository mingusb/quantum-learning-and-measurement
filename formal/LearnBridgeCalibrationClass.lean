import LearnBridgeRecordMeasure
import Mathlib.MeasureTheory.Measure.Count

/-!
# Calibration for any observation class between binary tests and adaptive histories
-/

open MeasureTheory Finset Filter ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace QuantumLearning.Calibration

universe u v w
variable {X : Type u} {H : Type v} {Y : Type w} [MeasurableSpace H] [MeasurableSpace Y]
  {μ : X → Measure H}
open ProductTest

variable {d : X → X → ℝ} {ε γ : ℝ} {S : Type*} {p : S → X → Set.Icc (0:ℝ) 1}
  {m n : ℕ} {P : Rule.{u,0} X}

def history (X : Type u) : Rule.{u,0} X := fun {_} [_] μ => Adaptive X μ

theorem history_regular (X : Type u) : Regular (history X) :=
  fun {_} [_] {_} h => h

theorem Dominated.finite [Finite H] [MeasurableSingletonClass H]
    [∀ x, IsProbabilityMeasure (μ x)] : Dominated μ := by
  refine ⟨Measure.count,inferInstance,fun x => Measure.le_iff.mpr ?_⟩
  intro A _
  rcases A.eq_empty_or_nonempty with h | ⟨t,ht⟩
  · simp [h]
  exact (prob_le_one).trans ((Measure.count_singleton t).symm.le.trans
    (measure_mono (Set.singleton_subset_iff.mpr ht)))

theorem history_includes (p : S → X → Set.Icc (0:ℝ) 1) : Includes (history X) p := by
  intro m n tests
  exact Adaptive.single Dominated.finite

theorem uniform_iff [Nonempty X] [Nonempty S] (hp : Includes P p)
    (hr : Regular P) (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ d x y + d y z) (hc : Contractive p d) (hr' : Resolves p d) :
    UniformCalibration P d ↔ Covered d :=
  ⟨fun h => uniform_necessary h hr hs ht, fun h =>
    hp.sufficient (calibrates_of_covered hc hr' h)⟩

#print axioms history_includes
#print axioms uniform_iff

end QuantumLearning.Calibration
