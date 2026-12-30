import StopBridgeLoopObservable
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

theorem Transition.of_source (κ : Kernel A Ω) [IsSFiniteKernel κ]
    (U : ∀ s, Ω → (E s).X) (hu : ∀ s, Measurable (U s))
    (he : ∀ s, (E s).mass = (κ s).map (U s)) (hf : ∀ s, Measurable (F s))
    (hm : Measurable (fun q : A × Ω => F q.1 (U q.1 q.2))) :
    Transition E F := by
  refine .of_events (fun _ => (hf _).aemeasurable) ?_
  intro T ht
  simp only [he,Measure.map_apply (hu _) ((hf _) ht)]
  exact Kernel.measurable_kernel_prodMk_left (κ := κ) (hm ht)

def Events.fixed (μ : Measure Ω) [IsFiniteMeasure μ] : Events :=
  ⟨Ω,inferInstance,μ,inferInstance,fun _ => True,Eventually.of_forall fun _ => trivial⟩

theorem Transition.of_fixed [IsFiniteMeasure μ] {G : A → Ω → Z}
    (hg : Measurable (Function.uncurry G)) :
    Transition (fun _ : A => Events.fixed μ) G := by
  refine .of_events (fun _ => (Measurable.of_uncurry_left hg).aemeasurable) ?_
  intro T ht
  exact measurable_measure_prodMk_left (ν := μ) (hg ht)

theorem Transition.of_kernel (κ : Kernel A Ω) [IsSFiniteKernel κ]
    [∀ s, IsFiniteMeasure (κ s)] {G : A → Ω → Z} (hg : Measurable (Function.uncurry G)) :
    Transition (fun s => Events.fixed (κ s)) G := by
  refine .of_events (fun _ => (Measurable.of_uncurry_left hg).aemeasurable) ?_
  intro T ht
  exact Kernel.measurable_kernel_prodMk_left (κ := κ) (hg ht)

#print axioms Transition.of_source
#print axioms Transition.of_fixed
#print axioms Transition.of_kernel
end Sequential
end Cuts
end Phase.Certification.Integrated
