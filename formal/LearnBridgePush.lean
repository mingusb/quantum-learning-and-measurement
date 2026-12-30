import LearnBridgeDiscretization
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Transporting integrals to the finite-label product
-/

open MeasureTheory Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest

variable {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]

def lawOf {Z : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (ν : Measure Z) [IsProbabilityMeasure ν] : Law Z where
  p z := ν.real {z}
  pos _ := measureReal_nonneg
  total := by
    simp

theorem law_product {Y : Fin n → Type*} [∀ i, Fintype (Y i)] [∀ i, MeasurableSpace (Y i)]
    [∀ i, MeasurableSingletonClass (Y i)] (ν : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (ν i)] (F : (∀ i, Y i) → ℝ) :
    ∫ x, F x ∂Measure.pi ν = (cube (fun i => lawOf (ν i))).avg F := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Law.avg, cube, lawOf, Measure.real, Measure.pi_singleton,
    ENNReal.toReal_prod, smul_eq_mul]

theorem measurable_encode (L : Labels X) : Measurable (encode L) :=
  Measurable.of_eval (fun i => (L i).measurable.comp (measurable_pi_apply i))

theorem measurable_from_encode (L : Labels X) (F : Cols L → ℝ) :
    Measurable (fun x => F (encode L x)) :=
  (measurable_of_countable F).comp (measurable_encode L)

def encodedLaw (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (L : Labels X) (i : Fin n) : Law (Fin (L i).m) :=
  have : IsProbabilityMeasure ((μ i).map (L i).code) :=
    (Measure.isProbabilityMeasure_map_iff (L i).measurable.aemeasurable).mpr inferInstance
  lawOf ((μ i).map (L i).code)

theorem push (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (L : Labels X) (F : Cols L → ℝ) :
    ∫ x, F (encode L x) ∂Measure.pi μ = (cube (encodedLaw μ L)).avg F := by
  have : ∀ i, IsProbabilityMeasure ((μ i).map (L i).code) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (L i).measurable.aemeasurable).mpr inferInstance
  rw [← integral_map (measurable_encode L).aemeasurable
    (measurable_of_countable F).aestronglyMeasurable]
  have hh := Measure.pi_map_pi (μ := μ) (f := fun i => (L i).code)
    (fun i => (L i).measurable.aemeasurable)
  unfold encode
  rw [hh, law_product]
  rfl

#print axioms push

end QuantumLearning.ProductTest
