import StopBridgeCountedRotate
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

open Operation

open QuantumLearning.Reset.Reuse

namespace Sequential
namespace Instruments

variable {I : Type} {B : Register} {C : I → Register}

open Engine Engine.Machine Loop
namespace Transfer
variable {G : Graph D} {h : G.H} {x : (G.gate h).X} {P : Mat (G.slots h).cell.X}
  {U : Mat D} {b : Bool}


structure Wiring (G : Graph D) (cap : ℕ) (S : ℝ) where
  good : G.Good cap S
  idle : G.H
  basis : (G.slots idle).cell.X

def cells (G : Graph D) (h : G.H) := (G.slots h).cell

abbrev Ports (G : Graph D) := Σ h, (G.gate h).X

def extra (G : Graph D) (j : Ports G) := (G.gate j.1).extra j.2

def joint (G : Graph D) (j : Ports G) := withDevice D (extra G j)

namespace Wiring
variable (W : Wiring G cap S)

def encode (W : Wiring G cap S) (h : G.H) : Readout (cells G h) (joint G) :=
  Atomic.read (X:=(G.gate h).X) (B:=cells G h) (C:=joint G) (fun x => ⟨h,x⟩)
    (G.gate h).encode (W.good h).encode

def active (W : Wiring G cap S) (h : G.H) (x : (G.gate h).X)
    (hg : (G.gate h).go x = true) : Readout (joint G ⟨h,x⟩) (cells G) :=
  Atomic.read (X:=(G.gate h).Y x) (B:=joint G ⟨h,x⟩) (C:=cells G) ((G.gate h).next x)
    ((G.gate h).decode x) ((W.good h).decode x hg)

def decode (W : Wiring G cap S) (h : G.H) (x : (G.gate h).X) :
    Readout (joint G ⟨h,x⟩) (cells G) :=
  if hg : (G.gate h).go x = true then W.active h x hg
  else Atomic.erase (C:=cells G) _ W.idle W.basis

theorem on_call (hg : (G.gate h).go x = true) :
    W.decode h x = W.active h x hg :=
  dite_eq_left hg

theorem reaches (hg : (G.gate h).go x = true) :
    ∀ y : (W.decode h x).Event,
      ∃ z : (G.gate h).Y x, (W.decode h x).tag y = (G.gate h).next x z := by
  rw [W.on_call hg]
  exact fun y => ⟨y.1,rfl⟩

#print axioms on_call
#print axioms reaches
end Wiring
end Transfer
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
