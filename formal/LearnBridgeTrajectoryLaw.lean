import LearnBridgeKrausHistory
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# From purified trajectory probabilities to a common finite reference
-/

open MeasureTheory Finset Filter ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace QuantumLearning.Calibration

universe u v w s
variable {X : Type u} {H : Type v} {Y : Type w} [MeasurableSpace H] [MeasurableSpace Y]
  {μ : X → Measure H}

def TrajectoryLaw (μ : X → Measure H) :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y) (b l : ℕ)
      (f : X → Y → ℝ≥0∞) (report : Y → H),
    IsProbabilityMeasure ν ∧ Measurable report ∧
    ∀ x, (∀ᵐ y ∂ν, Kraus.Weight.{w} b l (f x y)) ∧ μ x = (ν.withDensity (f x)).map report

theorem trajectory_bound {ν : Measure Y} [IsFiniteMeasure ν] {b l : ℕ}
    {f : X → Y → ℝ≥0∞} {report : Y → H} (hr : Measurable report)
    (hf : ∀ x, ∀ᵐ y ∂ν, Kraus.Weight.{s} b l (f x y)) :
    Dominated (fun x => (ν.withDensity (f x)).map report) := by
  let c := ENNReal.ofReal ((b:ℝ)^l)
  have : IsFiniteMeasure (c • ν) := by
    refine ⟨?_⟩
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)
  refine ⟨(c • ν).map report,inferInstance,fun x => Measure.map_mono ?_ hr⟩
  rw [← withDensity_const]
  exact withDensity_mono ((hf x).mono fun _ h => h.bound)

theorem TrajectoryLaw.dominated (h : TrajectoryLaw.{u,v,w} μ) : Dominated μ := by
  obtain ⟨Y,m,ν,b,l,f,report,hν,hr,h⟩ := h
  have he : μ = fun x => (ν.withDensity (f x)).map report := funext fun x => (h x).2
  rw [he]
  exact trajectory_bound hr (fun x => (h x).1)

#print axioms trajectory_bound
#print axioms TrajectoryLaw.dominated

end QuantumLearning.Calibration
