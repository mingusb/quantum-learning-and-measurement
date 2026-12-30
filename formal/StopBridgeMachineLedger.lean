import StopBridgeMachineGraph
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


namespace Graph

def eval (M : Graph D) (n : ℕ) (h : M.H) : Response D (M.slots h).cell.X :=
  fun P J b => M.process.logbook h P J n b

def initial (M : Graph D) (h : M.H) (x : (M.gate h).X)
    (P : Mat (D × ((M.gate h).extra x).X)) (b : Bool) :=
  P.trace.re • ((if (M.gate h).go x then 0 else reward ((M.gate h).payment x) b), (0:ℝ))

def future (M : Graph D) (n : ℕ) (h : M.H) (x : (M.gate h).X) :
    Response D (D × ((M.gate h).extra x).X) := fun P J b =>
  if (M.gate h).go x then
    (∑ y, M.eval n ((M.gate h).next x y)
      (push ((M.gate h).decode x y) (send J P)) J b) + P.trace.re • tick 1
  else P.trace.re • (reward ((M.gate h).payment x) b, (0:ℝ))

theorem start (M : Graph D) (n : ℕ) (h : M.H) (P : Mat (M.slots h).cell.X)
    (J : Mat (D × D)) (b : Bool) :
    M.eval n h P J b = ∑ x : (M.gate h).X, M.process.action b n h x (push ((M.gate h).encode x) P)
      (fun _ => J) := by
  change M.process.truncated b n h P (fun _ => J) = _
  rw [Loop.run_action]
  have hu := instrument_run (X₁:=(M.gate h).X) (B₁:=(M.slots h).cell)
    (C₁:=fun x => withDevice D ((M.gate h).extra x)) (V₁:=(M.gate h).encode)
    (M.process.action b n h)
  exact congrFun (congrFun hu P) (fun _ => J)

theorem first (M : Graph D) (h : M.H) (P : Mat (M.slots h).cell.X) (J : Mat (D × D))
    (b : Bool) :
    M.eval 0 h P J b = ∑ x, M.initial h x (push ((M.gate h).encode x) P) b :=
  M.start 0 h P J b

theorem observe (M : Graph D) (n : ℕ) (h : M.H) (x : (M.gate h).X)
    (P : Mat (D × ((M.gate h).extra x).X)) (J : Mat (D × D)) (b : Bool) :
    M.process.observe (M.process.truncated b n) h x P (fun _ => J) =
      ∑ y, M.eval n ((M.gate h).next x y) (push ((M.gate h).decode x y) P) J b := by
  have hu := instrument_run (X₁:=(M.gate h).Y x)
    (B₁:=withDevice D ((M.gate h).extra x))
    (C₁:=fun y => (M.slots ((M.gate h).next x y)).cell) (V₁:=(M.gate h).decode x)
    (fun y => M.process.truncated b n ((M.gate h).next x y))
  exact congrFun (congrFun hu P) (fun _ => J)

#print axioms start
#print axioms first
#print axioms observe
end Graph
end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
