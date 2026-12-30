import LearnBridgeCqAnswer

/-!
# Binary output encoding commutes with composition by a measurable continuation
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
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {s : Set Ω} {ν : Measure Y}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]

open Matrix ProbabilityTheory
namespace Register
variable (K : Kernel Y Ω) (h : State.Bundle ν (fun y => encoded (K y) s))

theorem bit_integral (hs : MeasurableSet s) (hf : ∀ y, IsFiniteMeasure (K y))
    (hi : Integrable (fun y => bit (K y) s) ν) :
    (∫ y, bit (K y) s ∂ν) = bit (K ∘ₘ ν) s := by
  apply Matrix.ext
  intro i j
  let L := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  change L (∫ y, bit (K y) s ∂ν) = bit (K ∘ₘ ν) s i j
  rw [← L.integral_comp_comm hi]
  change (∫ y, bit (K y) s i j ∂ν) = bit (K ∘ₘ ν) s i j
  by_cases hij : i = j
  · subst j
    simp_rw [bit,diagonal_apply_eq]
    rw [integral_complex_ofReal,Feedback.real_integral K ν
      (show MeasurableSet (labels s i) from by cases i; exact hs.compl; exact hs) hf]
  simp [bit,diagonal_apply_ne _ hij]

theorem bit_value (μ : Measure Ω) {t : Set Unit} (ht : MeasurableSet t) (h : () ∈ t) :
    (encoded μ s).op t = bit μ s := VectorMeasure.dirac_apply_of_mem ht h

theorem bit_zero (μ : Measure Ω) {t : Set Unit} (h : () ∉ t) :
    (encoded μ s).op t = 0 := VectorMeasure.dirac_apply_of_notMem h

theorem mix (hs : MeasurableSet s) (hf : ∀ y, IsFiniteMeasure (K y)) :
    h.mix = encoded (K ∘ₘ ν) s := by
  have he : h.mix.op = (encoded (K ∘ₘ ν) s).op := by
    apply VectorMeasure.ext
    intro t ht
    rw [h.mix_apply]
    by_cases hp : () ∈ t
    · have hi := h.integrable ht
      simp_rw [fun μ => bit_value (s := s) μ ht hp] at hi ⊢
      exact bit_integral K hs hf hi
    simp_rw [fun μ => bit_zero (s := s) μ hp]
    exact integral_zero _ _
  exact (show Function.Injective (@State.op Unit Bool _ _ _) from by
    rintro ⟨p,hp⟩ ⟨q,hq⟩ h
    cases h
    rfl) he

#print axioms bit_integral
#print axioms mix

end Register
end Cq
end QuantumLearning.Control
