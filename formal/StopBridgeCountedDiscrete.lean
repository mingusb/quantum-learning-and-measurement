import StopBridgeCountedInstall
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

namespace Wiring
variable (W : Wiring G cap S)


theorem input_recorded (h : G.H) (F : ∀ x, Reply D ((W.encode h).output x).X n) :
    (W.encode h).operation.Recorded F :=
  Atomic.recorded (X:=(G.gate h).X) (B:=cells G h) (C:=joint G)
    (label:=fun x => ⟨h,x⟩) (W₀:=(G.gate h).encode) (W.good h).encode F

theorem output_recorded (h : G.H) (x : (G.gate h).X) :
    ∀ F : ∀ y, Reply D ((W.decode h x).output y).X n, (W.decode h x).operation.Recorded F := by
  by_cases hg : (G.gate h).go x = true
  · rw [W.on_call hg]
    exact Atomic.recorded (X:=(G.gate h).Y x) (B:=joint G ⟨h,x⟩) (C:=cells G)
      (label:=(G.gate h).next x) (W₀:=(G.gate h).decode x) ((W.good h).decode x hg)
  rw [decode,dite_eq_right hg]
  exact Atomic.erase_recorded (C:=cells G) _ W.basis

theorem measured : W.board.loop.Measured where
  before b n j := W.input_recorded j.1 (W.board.loop.action b n j)
  after b n j i _ _ := W.output_recorded j.1 i.1
    (fun y => W.board.loop.truncated b n (W.board.step j i y))

theorem lawful : W.board.Lawful := ⟨W.proper,W.measured⟩

#print axioms input_recorded
#print axioms output_recorded
#print axioms lawful
end Wiring
end Transfer
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
