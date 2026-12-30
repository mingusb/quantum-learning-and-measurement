import LearnBridgeChoiDensity

/-!
# Realizing Choi observations by a measurable Kraus stack with a retained register
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe (Op)
open Setting Joint
open Readout Volterra
namespace Feedback

open Filter TopologicalSpace
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {s : Set Y}
  {ι : Type} [Fintype ι] [CompleteSpace H]

namespace Choi

abbrev Output (ι H : Type) := Register ι (Register ι H)

def stackLinear : Op (Register ι H) →ₗ[ℂ] (H →L[ℂ] Output ι H) where
  toFun := kraus
  map_add' A B := by
    apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    rfl
  map_smul' c A := by
    apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    rfl

variable [FiniteDimensional ℂ H] [Nontrivial H]

namespace Process
variable (P : Process Y ι H)

def stack (y : Y) := kraus (CFC.sqrt (P.density y))

theorem stack_measurable : StronglyMeasurable P.stack :=
  (stackLinear (ι := ι) (H := H)).continuous_of_finiteDimensional.comp_stronglyMeasurable
    (sqrt_strong P.strong P.density_pos)

theorem stack_effect (y : Y) :
    effect (P.stack y) = sumBlocks (H := H) ι (P.density y) := by
  rw [stack,Choi.stack_effect,sqrt_effect (P.density_pos y)]

theorem stack_integrable : Integrable (fun y => effect (P.stack y)) P.reference := by
  simp_rw [P.stack_effect]
  exact (sumBlocks (H := H) ι).integrable_comp P.integrable

theorem stack_integral (hs : MeasurableSet s) :
    (∫ y in s, effect (P.stack y) ∂P.reference) = sumBlocks (H := H) ι (P.op s) := by
  simp_rw [P.stack_effect]
  rw [(sumBlocks (H := H) ι).integral_comp_comm P.integrable.integrableOn,
    P.density_integral hs]

def instrument : Instrument P.reference H (Output ι H) where
  stack := P.stack
  integrable := P.stack_integrable
  total := by
    simpa only [setIntegral_univ,P.total] using P.stack_integral MeasurableSet.univ

theorem trace_ae :
    ∀ᵐ y ∂P.reference, P.instrument.weight y = (Module.finrank ℂ H : ℝ) := by
  filter_upwards [P.density_trace] with y hy
  change (∑ i, ‖P.stack y (stdOrthonormalBasis ℂ H i)‖^2) = _
  rw [← trace_effect,P.stack_effect]
  exact hy

theorem norm_ae : ∀ᵐ y ∂P.reference, ‖P.stack y‖ ≤ Real.sqrt (Module.finrank ℂ H) := by
  filter_upwards [P.trace_ae] with y hy
  refine (Real.le_sqrt (norm_nonneg (P.stack y)) (dimension (H := H)).le).mpr ?_
  exact (Detector.opNorm_trace (stdOrthonormalBasis ℂ H) (P.stack y)).trans_eq hy

#print axioms stack_measurable
#print axioms stack_integral
#print axioms trace_ae
#print axioms norm_ae

end Process
end Choi
end Feedback
end QuantumLearning.Control
