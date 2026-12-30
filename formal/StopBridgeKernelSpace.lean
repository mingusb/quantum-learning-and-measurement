import StopBridgePrefixStops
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


structure Register where
  X : Type
  finite : Fintype X
  decide : DecidableEq X

attribute [instance] Register.finite Register.decide

def withDevice (D : Type) [Fintype D] [DecidableEq D] (E : Register) : Register :=
  ⟨D × E.X,inferInstance,inferInstance⟩

structure Events where
  X : Type
  measurable : MeasurableSpace X
  mass : Measure X
  finite : IsFiniteMeasure mass
  good : X → Prop
  full : ∀ᵐ x ∂mass, good x

attribute [instance] Events.measurable Events.finite

structure Instrument (B : Register) (Y : Events) (C : Y.X → Register) where
  rank : Y.X → Type
  finite : ∀ x, Fintype (rank x)
  factors : ∀ x, rank x → Matrix (C x).X B.X ℂ

attribute [instance] Instrument.finite

namespace Instrument

variable {B : Register} {Y : Events} {C : Y.X → Register} (M : Instrument B Y C)

structure Valid : Prop where
  integrable : Integrable (fun x => effect (M.factors x)) Y.mass
  total : (∫ x, effect (M.factors x) ∂Y.mass) = 1

def run (G : ∀ x, Reply D (C x).X n) : Reply D B.X n :=
  Reply.average Y.mass M.factors G

def Recorded (G : ∀ x, Reply D (C x).X n) : Prop := Reply.Recorded Y.mass M.factors G

variable {M} {G : ∀ x, Reply D (C x).X n}

theorem Valid.keep (h : M.Valid) (hs : 0 ≤ s) (hm : M.Recorded G)
    (hf : ∀ x, Y.good x → Reduced cap S fresh s (G x)) :
    Reduced cap S fresh s (M.run G) :=
  .average hs hm Y.full h.integrable h.total hf

theorem Valid.prepare (h : M.Valid) (hs : 0 ≤ s) (hm : M.Recorded G)
    (hf : ∀ x, Y.good x → Prepare.Works cap S fresh s (M.factors x) (G x)) :
    Reduced cap S fresh s (M.run G) :=
  Prepare.Works.average hs hm Y.full h.integrable h.total hf

#print axioms Valid.keep
#print axioms Valid.prepare
end Instrument
end Sequential
end Cuts
end Phase.Certification.Integrated
