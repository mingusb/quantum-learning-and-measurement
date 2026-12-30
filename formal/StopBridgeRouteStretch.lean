import StopBridgeMachineCaps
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




namespace Sequential
variable {f : ℕ → Ledger} {H : Type} {P₀ C₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}

namespace Loop
variable {M : Loop D H} {root h : H} {x : (M.choice h).X}
  {y : (M.record h x).X} {P : M.State h} {cuts : List ℕ} {b k L : ℕ} {Q : ℝ}


structure Core (M : Loop D H) : Prop where
  before : ∀ h, (M.before h).Valid
  reward : ∀ h x, (M.choice h).good x → M.go h x = false →
    M.approve h x ∈ Set.Icc (0:ℝ) 1
  ready : ∀ h x, (M.choice h).good x → M.go h x = true →
    Nonempty (M.memory h).X ∧ Nonempty (M.Output h x)
  after : ∀ h x, (M.choice h).good x → M.go h x = true → (M.after h x).Valid
  reset : ∀ h x, (M.choice h).good x → M.go h x = true →
    ∀ y, (M.record h x).good y → M.fresh (M.step h x y) = true →
      Fintype.card (M.memory (M.step h x y)).X = 1

theorem Legal.core (l : Legal cap S M) : M.Core where
  before := l.before
  reward := l.reward
  ready := l.ready
  after := l.after
  reset h x hx hg y hy hf := by
    have hu := l.update h x hx hg y hy
    dsimp only at hu
    rw [ite_eq_left hf] at hu
    exact hu.1

inductive Live (M : Loop D H) (root : H) : H → Prop
  | start : Live M root root
  | step {h : H} {x : (M.choice h).X} {y : (M.record h x).X}
      (hl : Live M root h) (hx : (M.choice h).good x) (hg : M.go h x = true)
      (hy : (M.record h x).good y) : Live M root (M.step h x y)

def width (M : Loop D H) (h : H) :=
  if M.fresh h then 1 else Fintype.card (M.memory h).X

inductive Stretch (M : Loop D H) : H → List ℕ → Prop
  | nil (h : H) : Stretch M h []
  | last {h : H} {x : (M.choice h).X}
      (hx : (M.choice h).good x) (hg : M.go h x = true) : Stretch M h [M.width h]
  | next {h : H} {x : (M.choice h).X} {y : (M.record h x).X} {cuts : List ℕ}
      (hx : (M.choice h).good x) (hg : M.go h x = true) (hy : (M.record h x).good y)
      (hc : M.fresh (M.step h x y) = false) (hs : Stretch M (M.step h x y) cuts) :
      Stretch M h (M.width h :: cuts)

theorem Stretch.first (h₀ : M.Stretch h cuts) :
    cuts = [] ∨ ∃ rest, cuts = M.width h :: rest := by
  cases h₀ with
  | nil => exact .inl rfl
  | last => exact .inr ⟨[],rfl⟩
  | next => exact .inr ⟨_,rfl⟩

theorem Stretch.fresh_first (h₀ : M.Stretch h cuts) (hf : M.fresh h = true) :
    cuts = [] ∨ ∃ rest, cuts = 1 :: rest := by
  simpa only [width,ite_eq_left hf] using h₀.first

#print axioms Legal.core
#print axioms Stretch.fresh_first
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
