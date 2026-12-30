import StopBridgeSliceProgram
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

open Loop
namespace Slice

variable {H : Type} {M : Loop D H} {h : H} {x : (M.choice h).X}
  {P : M.State h} {Q : Mat (M.Output h x)} {b : Bool}
  {T : Mat D} {A : Mat (D × D) → Prop} {l : Limit} {perfect : Bool}
  {U : Known.Test T H} {R : Board.Trial T} {w₀ : Option ℕ}


namespace Program
variable (W : Program M b)
variable {j : Point H} {i : W.Input j}

abbrev Ports (M : Loop D H) := Σ h, (M.choice h).X

def extra (M : Loop D H) (a : Ports M) := M.extra a.1 a.2

def joint (M : Loop D H) (a : Ports M) := withDevice D (extra M a)

def port (j : Point H) (i : W.Input j) : Ports M := ⟨j.2,W.choose j i⟩

instance input_labels (j : Point H) : Fintype (W.Input j) := (W.front j.1 j.2).labels

def input (j : Point H) : Readout (cells M j) (joint M) :=
  Atomic.read (X:=W.Input j) (B:=cells M j) (C:=joint M)
    (W.port j) (W.front j.1 j.2).op (W.front j.1 j.2).complete

def past (j : Point H) (i : W.Input j) (hg : W.active j i = true) :=
  W.back (j.1 - 1) j.2 (W.choose j i) (W.choice_good j i) hg

def toPoint (j : Point H) (i : W.Input j) (y : (M.record j.2 (W.choose j i)).X) :
    Point H := (j.1 - 1,M.step j.2 (W.choose j i) y)

def shift (j : Point H) (i : W.Input j) (hg : W.active j i = true)
    (z : (W.past j i hg).Key) : Point H := W.toPoint j i ((W.past j i hg).slot z)

def expose (j : Point H) (i : W.Input j) (hg : W.active j i = true) :
    Readout (joint M (W.port j i)) (cells M) :=
  Atomic.read (X:=(W.past j i hg).Key) (B:=joint M (W.port j i)) (C:=cells M)
    (W.shift j i hg) (W.past j i hg).op (W.past j i hg).complete

def output (j : Point H) (i : W.Input j) : Readout (joint M (W.port j i)) (cells M) :=
  if hg : W.active j i = true then W.expose j i hg
  else Atomic.erase (C:=cells M) _ (0,W.base) W.basis

theorem output_eq (hg : W.active j i = true) : W.output j i = W.expose j i hg :=
  dite_eq_left hg

theorem reaches (hg : W.active j i = true) :
    ∀ y : (W.output j i).Event,
      ∃ z : (W.past j i hg).Key, (W.output j i).tag y = W.shift j i hg z := by
  rw [W.output_eq hg]
  exact fun y => ⟨y.1,rfl⟩

#print axioms output_eq
#print axioms reaches
end Program
end Slice
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
