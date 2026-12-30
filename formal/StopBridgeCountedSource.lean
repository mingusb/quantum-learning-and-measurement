import StopBridgeCountedFiniteTrial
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

variable {A B : Mat (D × D) → Prop} {P₀ C₀ : Mat (D × D) → ℝ}
  {l : Limit} {T : Mat D} {k : ℕ}


structure Source (D : Type) [Fintype D] [DecidableEq D] (k n : ℕ) (S : ℝ) where
  graph : Graph D
  circuit : Wiring graph k S
  root : graph.H
  fresh : (graph.slots root).fresh = true
  initial : Mat (graph.slots root).cell.X
  positive : initial.PosSemidef
  unit : initial.trace = 1
  ends : graph.process.Ends root n

namespace Source
variable (A₀ : Source D k n S)

def test (ht : Tᴴ * T = 1) : Board.Trial T :=
  A₀.circuit.trial ht A₀.fresh A₀.positive A₀.unit A₀.ends

def Gives (P C : Mat (D × D) → ℝ) :=
  ∀ J, Channel J → A₀.graph.eval n A₀.root A₀.initial J true = (P J,C J)

def Fits (l : Limit) :=
  ∀ h, A₀.graph.process.Hit A₀.root h → (A₀.graph.slots h).fresh = true →
    ∀ cuts, A₀.graph.process.Walk h cuts → l.Fits D cuts

theorem by_limit (ht : Tᴴ * T = 1) : (A₀.test ht).By n :=
  (A₀.circuit.runs ht A₀.fresh A₀.positive A₀.unit A₀.ends).1

theorem delivered (ht : Tᴴ * T = 1) (J : Mat (D × D)) :
    (A₀.test ht).record J = A₀.graph.process.logbook A₀.root A₀.initial J :=
  (A₀.circuit.runs ht A₀.fresh A₀.positive A₀.unit A₀.ends).2 J

theorem literal (ht : Tᴴ * T = 1) (hf : A₀.Fits l) : (A₀.test ht).Literal l :=
  fun j hj hh cuts hw =>
    hf j.1 (Wiring.hit (W:=A₀.circuit) hj) hh cuts (Wiring.walk (W:=A₀.circuit) hw)

def rotated (u : Uᴴ * U = 1) : Source D k n S where
  graph := rotate A₀.graph U
  circuit := ⟨rotate_good A₀.circuit.good u,A₀.circuit.idle,A₀.circuit.basis⟩
  root := A₀.root
  fresh := A₀.fresh
  initial := A₀.initial
  positive := A₀.positive
  unit := A₀.unit
  ends := rotate_ends A₀.ends U

theorem rotated_fits (u : Uᴴ * U = 1) (hf : A₀.Fits l) : (A₀.rotated u).Fits l :=
  fun j hj hh cuts hw => hf j (post_hit (V₁:=U) hj) hh cuts (post_walk (V₁:=U) hw)

#print axioms by_limit
#print axioms delivered
#print axioms literal
#print axioms rotated_fits
end Source
end Transfer
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
