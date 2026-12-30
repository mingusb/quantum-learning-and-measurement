import LearnBridgeRecordTree

/-!
# Exact finite-model reduction of arbitrary mid-exposure records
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
  {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe Setting Joint
open Readout Volterra
namespace Feedback

open Filter ProbabilityTheory Calibration
open scoped Topology
universe u
variable {X : Type*} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {M : X → Device.{u} a} {ν : Measure Y} {μ : X → Measure Ω}
  {l b r : ℝ}
  [CompleteSpace H] [FiniteDimensional ℂ H]
  [CompleteSpace G] [FiniteDimensional ℂ G]
  {v : ∀ x, Joint (M x).E H}

theorem real_integrable (K : Kernel Y Ω) {s : Set Ω} (hs : MeasurableSet s)
    (hf : IsFiniteMeasure (K ∘ₘ ν)) :
    Integrable (fun y => (K y).real s) ν := by
  refine integrable_toReal_of_lintegral_ne_top (K.measurable_coe hs).aemeasurable ?_
  rw [← comp_apply _ _ hs]
  exact measure_ne_top _ _

theorem real_integral (K : Kernel Y Ω) (ν : Measure Y) {s : Set Ω} (hs : MeasurableSet s)
    (hf : ∀ y, IsFiniteMeasure (K y)) :
    (∫ y, (K y).real s ∂ν) = (K ∘ₘ ν).real s := by
  simp only [Measure.real,comp_apply _ _ hs]
  exact integral_toReal (K.measurable_coe hs).aemeasurable
    (Eventually.of_forall fun y => measure_lt_top _ _)

namespace Tree

theorem reduce {ι : Type*} [Fintype ι] (z : ι → X)
    (h : Tree M r l v μ) {s : Set Ω} (hs : MeasurableSet s) :
    ∃ D : Dilation H, ∀ i, D.run (M (z i)).bath l r (v (z i)) = (μ (z i)).real s := by
  induction h with
  | endAt h v S D =>
    refine ⟨Dilation.single S (D.branch s) (D.small hs),fun i => ?_⟩
    rw [Dilation.single_run,Measure.real,Detector.local_apply _ _ hs,
      ENNReal.toReal_ofReal (sq_nonneg _)]
  | @branch H G _ _ _ _ _ _ _ _ l b hl hr v S Y _ ν _ I K tail ih =>
    have hf := (Tree.branch hl hr v S I K tail).finite
    let q : Y → ι → ℝ := fun y i => (K (z i) y).real s
    have hq (i : ι) : Integrable (fun y => q y i) ν :=
      real_integrable _ hs (hf (z i))
    obtain ⟨n,c,w,hw,hA,he⟩ := I.quadrature (q := q) hq
    choose D hD using fun j => ih (c j)
    refine ⟨Dilation.combine S (fun j => I.stack (c j)) w D b hw hA,fun i => ?_⟩
    rw [Dilation.combine_run _ _ _ _ _ _ _ hl hr]
    refine Eq.trans (b := ∑ j, w j * q (c j) i) ?_ ((he i).trans
      (real_integral _ _ hs (fun y => (tail y).finite (z i))))
    exact sum_congr rfl (fun j _ => congrArg (w j * ·) (hD j i))

#print axioms reduce

end Tree
end Feedback
end QuantumLearning.Control
