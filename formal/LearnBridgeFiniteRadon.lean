import LearnBridgeFeedbackCalibration
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# A finite-dimensional vector density from the scalar Radon–Nikodym theorem
-/

open Finset MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control.Feedback

variable {Y V : Type*} [MeasurableSpace Y] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ν : Measure Y} [SigmaFinite ν] {s : Set Y}

theorem finite_radon (Q : VectorMeasure Y V)
    (h : ∀ s, MeasurableSet s → ν s = 0 → Q s = 0) :
    ∃ D : Y → V, Integrable D ν ∧ ∀ s, MeasurableSet s → (∫ y in s, D y ∂ν) = Q s := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let B := Module.finBasis ℝ V
  let σ : Fin (Module.finrank ℝ V) → SignedMeasure Y :=
    fun i => Q.mapRange (B.coord i).toAddMonoidHom (B.coord i).continuous_of_finiteDimensional
  have hc (i) : σ i ≪ᵥ ν.toENNRealVectorMeasure := by
    intro s hs
    by_cases hm : MeasurableSet s
    · rw [Measure.toENNRealVectorMeasure_apply,ite_eq_left hm] at hs
      change B.coord i (Q s) = 0
      rw [h s hm hs,map_zero]
    exact (σ i).not_measurable' hm
  let F (i : Fin (Module.finrank ℝ V)) (y : Y) := (σ i).rnDeriv ν y • B i
  have hf (i) : Integrable (F i) ν := ((σ i).integrable_rnDeriv ν).smul_const _
  refine ⟨fun y => ∑ i, F i y,integrable_finsetSum _ (fun i _ => hf i),?_⟩
  intro s hs
  rw [integral_finsetSum _ (fun i _ => (hf i).integrableOn)]
  refine Eq.trans ?_ (B.sum_repr (Q s))
  refine sum_congr rfl fun i _ => ?_
  unfold F
  rw [integral_smul_const,← withDensityᵥ_apply ((σ i).integrable_rnDeriv ν) hs,
    (σ i).withDensityᵥ_rnDeriv_eq ν (hc i)]
  rfl

#print axioms finite_radon

end QuantumLearning.Control.Feedback
