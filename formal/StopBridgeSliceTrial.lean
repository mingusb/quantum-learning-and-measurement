import StopBridgeSliceReach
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

def FiniteTree (R : Board.Trial T) :=
  Branching R.board.loop ∧ {j | R.board.loop.Hit R.root j}.Finite

theorem inhabited (ht : P.trace = 1) : Nonempty (M.memory h).X := by
  by_contra! hem
  have hz : P.trace = 0 := by simp [Matrix.trace]
  exact one_ne_zero (ht.symm.trans hz)

def design (U : Known.Test T H) (b : Bool) : Program U.loop b :=
  Ready.program ⟨U.core,U.measured⟩ b U.root
    (inhabited (M:=U.loop) (h:=U.root) U.unit).some

def truncate (ht : Tᴴ * T = 1) (U : Known.Test T H) (b : Bool) (n : ℕ) :
    Board.Trial T where
  board := (design U b).board
  valid := (design U b).lawful
  root := (design U b).up (n,U.root)
  fresh := U.fresh
  initial := U.initial
  positive := U.positive
  unit := U.unit
  halt := by
    let W := design U b
    let a := W.up (n,U.root)
    have hp : (U.initial : W.board.State a).PosSemidef := U.positive
    have hj := unitary_channel T ht
    rw [W.lawful.book_eq (h:=a) hp hj]
    exact Transfer.halt (W.lawful.bound a) U.fresh hp U.unit (W.ends a) hj

theorem finite_tree (ht : Tᴴ * T = 1) (U : Known.Test T H) (b : Bool) (n : ℕ) :
    FiniteTree (truncate ht U b n) :=
  ⟨(design U b).branching,(design U b).reachable _⟩

theorem hard (ht : Tᴴ * T = 1) (U : Known.Test T H) (b : Bool) (n : ℕ) :
    (truncate ht U b n).By n :=
  (design U b).ends ((design U b).up (n,U.root))

theorem record (ht : Tᴴ * T = 1) (U : Known.Test T H) (b : Bool) (n : ℕ) (hj : Channel J) :
    (truncate ht U b n).record J n b = U.book J n b :=
  (design U b).delivers n U.root U.initial U.positive _ (fun _ => hj)

#print axioms finite_tree
#print axioms hard
#print axioms record
end Slice
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
