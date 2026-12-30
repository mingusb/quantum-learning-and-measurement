import StopBridgeCountedErase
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


def rotate (G : Graph D) (U : Mat D) : Graph D :=
  {G with gate := fun h =>
    {G.gate h with decode := fun x y =>
      (G.gate h).decode x y * channelTail (r:=((G.gate h).extra x).X) U}}

theorem process_rotate (G : Graph D) (U : Mat D) :
    (rotate G U).process = G.process.post U := rfl

theorem rotate_good (hg : G.Good cap S) (hu : Uᴴ * U = 1) :
    (rotate G U).Good cap S := by
  intro h
  refine ⟨(hg h).credit,(hg h).encode,(hg h).payment,(hg h).ready,(hg h).allowed,?_,(hg h).update⟩
  intro x hx
  exact Atomic.rotate_complete (tail_unitary ((G.gate h).extra x).X hu) ((hg h).decode x hx)

theorem rotate_value (G : Graph D) (U : Mat D) (n : ℕ) (h : G.H)
    (P : Mat (G.slots h).cell.X) (J : Mat (D × D)) :
    (rotate G U).eval n h P J = G.eval n h P (channelTarget U J) :=
  congrFun (post_logbook G.process U h P J) n

theorem rotate_ends (hn : G.process.Ends h n) (U : Mat D) :
    (rotate G U).process.Ends h n := hn.post U

#print axioms process_rotate
#print axioms rotate_good
#print axioms rotate_value
#print axioms rotate_ends
end Transfer
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
