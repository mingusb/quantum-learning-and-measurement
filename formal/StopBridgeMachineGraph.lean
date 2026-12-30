import StopBridgeMachineCount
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


structure Meter where
  cell : Register
  fresh : Bool
  credit : ℝ

def Meter.fee (r : Meter) (D : Type) [Fintype D] := edge r.cell.X D r.fresh

def Meter.left (r : Meter) (D : Type) [Fintype D] := r.credit - r.fee D

def Meter.fits (r : Meter) (S s : ℝ) :=
  if r.fresh then Fintype.card r.cell.X = 1 ∧ r.credit ≤ S else r.credit ≤ s

structure Gate (D H : Type) [Fintype D] [DecidableEq D]
    (r : Meter) (slots : H → Meter) where
  X : Type
  labels : Fintype X
  extra : X → Register
  encode : ∀ x, Matrix (D × (extra x).X) r.cell.X ℂ
  go : X → Bool
  payment : X → ℝ
  Y : X → Type
  outcomes : ∀ x, Fintype (Y x)
  next : ∀ x, Y x → H
  decode : ∀ x y, Matrix (slots (next x y)).cell.X (D × (extra x).X) ℂ

attribute [instance] Gate.labels Gate.outcomes

structure Gate.Good {D H : Type} [Fintype D] [DecidableEq D]
    {r : Meter} {slots : H → Meter} (g : Gate D H r slots) (cap : ℕ) (S : ℝ) : Prop where
  credit : 0 ≤ r.credit
  encode : Complete g.encode
  payment : ∀ x, g.go x = false → g.payment x ∈ Set.Icc (0:ℝ) 1
  ready : ∀ x, g.go x = true → Nonempty r.cell.X ∧ Nonempty (D × (g.extra x).X)
  allowed : ∀ x, g.go x = true → (r.fresh = true ∨ 2 ≤ Fintype.card r.cell.X) ∧
    r.fee D ≤ cap ∧ 0 ≤ r.left D
  decode : ∀ x, g.go x = true → Complete (g.decode x)
  update : ∀ x, g.go x = true → ∀ y, (slots (g.next x y)).fits S (r.left D)

structure Graph (D : Type) [Fintype D] [DecidableEq D] where
  H : Type
  finite : Fintype H
  slots : H → Meter
  gate : ∀ h, Gate D H (slots h) slots

attribute [instance] Graph.finite

namespace Graph

def Good (M : Graph D) (cap : ℕ) (S : ℝ) := ∀ h, (M.gate h).Good cap S

def process (M : Graph D) : Loop D M.H where
  memory h := (M.slots h).cell
  fresh h := (M.slots h).fresh
  credit h := (M.slots h).credit
  choice h := events (M.gate h).X
  extra h := (M.gate h).extra
  before h := instrument (M.slots h).cell (M.gate h).X
    (fun x => withDevice D ((M.gate h).extra x)) (M.gate h).encode
  go h := (M.gate h).go
  approve h := (M.gate h).payment
  record h x := @events ((M.gate h).Y x) ((M.gate h).outcomes x)
  step h := (M.gate h).next
  after h x := @instrument (withDevice D ((M.gate h).extra x)) ((M.gate h).Y x)
    ((M.gate h).outcomes x) (fun y => (M.slots ((M.gate h).next x y)).cell) ((M.gate h).decode x)

theorem legal {M : Graph D} (h : M.Good cap S) : M.process.Legal cap S where
  credit i := (h i).credit
  before i := instrument_valid (X₁:=(M.gate i).X)
    (C₁:=fun x => withDevice D ((M.gate i).extra x)) (V₁:=(M.gate i).encode)
    (B₁:=(M.slots i).cell) (h i).encode
  reward i x _ hx := (h i).payment x hx
  ready i x _ hx := (h i).ready x hx
  allowed i x _ hx := (h i).allowed x hx
  after i x _ hx := @instrument_valid ((M.gate i).Y x) ((M.gate i).outcomes x)
    (withDevice D ((M.gate i).extra x))
    (fun y => (M.slots ((M.gate i).next x y)).cell) ((M.gate i).decode x)
    ((h i).decode x hx)
  update i x _ hx y _ := (h i).update x hx y

theorem measured (M : Graph D) : M.process.Measured where
  before _ _ i := instrument_recorded (X₁:=(M.gate i).X)
    (C₁:=fun x => withDevice D ((M.gate i).extra x)) (V₁:=(M.gate i).encode)
    (B₁:=(M.slots i).cell) _
  after _ _ i x _ _ := by
    let _ : Fintype ((M.gate i).Y x) := (M.gate i).outcomes x
    exact instrument_recorded (X₁:=(M.gate i).Y x)
      (C₁:=fun y => (M.slots ((M.gate i).next x y)).cell) (V₁:=(M.gate i).decode x)
      (B₁:=withDevice D ((M.gate i).extra x)) _

#print axioms legal
#print axioms measured
end Graph
end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
