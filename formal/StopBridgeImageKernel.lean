import StopBridgeCampaignPrice
import Mathlib.Probability.Kernel.MeasurableIntegral
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}
open Sampling
variable {fresh : Bool} {s : ℝ} {J : Mat (D × D)} {P : Mat B}
  {A : Matrix C B ℂ} {M : I → Matrix C B ℂ} {L' : I → Type}
  [∀ i, Fintype (L' i)] [∀ i, DecidableEq (L' i)]

variable {R₁ R₂ : Reply D B n} {p : ℝ} {a : Col C}
  {K : Fin n → Mat (D × D)}
  {V : ∀ i, Matrix (L' i) B ℂ} {G' : ∀ i, Reply D (L' i) n}

open Operation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {good : Ω → Prop}
  {C₀ I₀ : Ω → Type} [∀ x, Fintype (C₀ x)] [∀ x, DecidableEq (C₀ x)] [∀ x, Fintype (I₀ x)]
  {N₀ : ∀ x, I₀ x → Matrix (C₀ x) B ℂ} {G₀ : ∀ x, Reply D (C₀ x) n}

namespace Sequential
variable {a : ℝ}


open ProbabilityTheory
variable {A Z : Type} [MeasurableSpace A] [MeasurableSpace Z]
    {E : A → Events} {F : ∀ s, (E s).X → Z}

structure Transition (E : A → Events) (F : ∀ s, (E s).X → Z) : Prop where
  point : ∀ s, AEMeasurable (F s) (E s).mass
  image : Measurable (fun s => (E s).mass.map (F s))

theorem Transition.of_events (h : ∀ s, AEMeasurable (F s) (E s).mass)
    (hp : ∀ T : Set Z, MeasurableSet T → Measurable (fun s => (E s).mass ((F s) ⁻¹' T))) :
    Transition E F := by
  refine ⟨h,Measure.measurable_of_measurable_coe _ (fun T hT => ?_)⟩
  simpa only [Measure.map_apply_of_aemeasurable (h _) hT] using hp T hT

def Transition.kernel (h : Transition E F) : Kernel A Z :=
  ⟨_,h.image⟩

theorem Transition.average (h : Transition E F) {g : Z → ℝ × ℝ} (hg : Measurable g) :
    Measurable (fun s => ∫ x, g (F s x) ∂(E s).mass) := by
  have hx : Measurable (fun s => ∫ y, g y ∂h.kernel s) :=
    (StronglyMeasurable.integral_kernel hg.stronglyMeasurable).measurable
  change Measurable (fun s => ∫ y, g y ∂(E s).mass.map (F s)) at hx
  simpa only [integral_map (h.point _) hg.aestronglyMeasurable] using hx

theorem Transition.observe (h : Transition E F) {g : Z → ℝ × ℝ} (hg : Measurable g) (s : A) :
    AEStronglyMeasurable (fun x => g (F s x)) (E s).mass :=
  (hg.comp_aemeasurable (h.point s)).aestronglyMeasurable

#print axioms Transition.of_events
#print axioms Transition.average
#print axioms Transition.observe
end Sequential
end Cuts
end Phase.Certification.Integrated
