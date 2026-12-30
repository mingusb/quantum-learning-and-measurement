import StopBridgeRouteUniform
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory
open QuantumLearning.CombFactor hiding Register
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



namespace Engine
variable {fresh : Bool} {s : ℝ} {F' : Flow D (D × E) Y}
  {Y' : I → Type} [∀ i, Fintype (Y' i)] {P' : ∀ i, Flow D (L' i) (Y' i)}
  {M' : Matrix Y B ℂ} {u₀ : Col B} {G₀ : ∀ y, Run D (Z y)}

variable {v₀ : Y → Value D} {v₁ v₂ : Value D} {P₁ P₂ : Response D B}

variable {P₀ C₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}

namespace Machine
open Sequential
variable {X₁ : Type} [Fintype X₁] {B₁ : Register} {C₁ : X₁ → Register}
  {V₁ : ∀ x : X₁, Matrix (C₁ x).X B₁.X ℂ}

variable {H₀ H₁ : Type} {r₁ : Meter} {slots₀ : H₀ → Meter} {g₁ : Gate D H₀ r₁ slots₀}
  {M₀ : Graph D} {h₀ : M₀.H} {V₀ : Value D}


variable {U : Deck D B} {U₁ : Deck D (D × E)} {U₂ : ∀ i, Deck D (L' i)}
  {v₃ : ∀ i, Response D (L' i)} {P₃ : Response D (D × E)}
variable {k t : ℕ} {l : Loop.Limit} {G₁ : X₁ → Graph D}


def Gate.Pinned {D H : Type} [Fintype D] [DecidableEq D]
    {r : Meter} {slots : H → Meter} (g : Gate D H r slots) (k : ℕ) :=
  ∀ x, g.go x = true → r.fresh = true ∨ Fintype.card r.cell.X = k+1

def Graph.Pinned (M : Graph D) (k : ℕ) := ∀ h, (M.gate h).Pinned k

def Deck.Pinned (U : Deck D B) (k : ℕ) := ∀ i, (U.M i).Pinned k

theorem Graph.Pinned.uniform (hp : M₀.Pinned k) : M₀.process.Uniform k :=
  fun h x _ hg => hp h x hg

theorem Graph.Pinned.attach {g : Gate D M₀.H r₁ M₀.slots}
    (hp : M₀.Pinned k) (hg : g.Pinned k) : (M₀.attach g).Pinned k := by
  rintro (_|h)
  · exact hg
  exact hp h

theorem Graph.Pinned.union (h : ∀ i, (G₁ i).Pinned k) : (Graph.union G₁).Pinned k :=
  fun z => h z.1 z.2

theorem Gate.blank_pinned {g : Gate D H₀ (blank S) slots₀} : g.Pinned k :=
  fun _ _ => .inl rfl

omit [DecidableEq B] in
theorem Deck.Pinned.join (U : Deck D B) (S : ℝ) (a : Col B) :
    (U.join S a).Pinned k := Gate.blank_pinned

theorem Deck.Pinned.singleton (hu : U₁.Pinned k)
    (hb : fresh = true ∨ Fintype.card B = k+1) :
    (singleton fresh s W U₁).Pinned k :=
  fun _ => (Graph.Pinned.union hu).attach (g:=call fresh s W U₁) (fun _ _ => hb)

#print axioms Graph.Pinned.uniform
#print axioms Graph.Pinned.attach
#print axioms Graph.Pinned.union
#print axioms Deck.Pinned.singleton
end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
