import StopBridgeKernelWeight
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

open Operation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {good : Ω → Prop}
  {C₀ I₀ : Ω → Type} [∀ x, Fintype (C₀ x)] [∀ x, DecidableEq (C₀ x)] [∀ x, Fintype (I₀ x)]
  {N₀ : ∀ x, I₀ x → Matrix (C₀ x) B ℂ} {G₀ : ∀ x, Reply D (C₀ x) n}

namespace Sequential
variable {a : ℝ}

variable {H : Type}


structure Loop (D H : Type) [Fintype D] [DecidableEq D] where
  memory : H → Register
  fresh : H → Bool
  credit : H → ℝ
  choice : H → Events
  extra : ∀ h, (choice h).X → Register
  before : ∀ h, Instrument (memory h) (choice h) (fun x => withDevice D (extra h x))
  go : ∀ h, (choice h).X → Bool
  approve : ∀ h, (choice h).X → ℝ
  record : ∀ h, (choice h).X → Events
  step : ∀ h x, (record h x).X → H
  after : ∀ h x, Instrument (withDevice D (extra h x)) (record h x)
    (fun y => memory (step h x y))

namespace Loop
variable (M : Loop D H)

abbrev State (h : H) := Mat (M.memory h).X
abbrev Output (h : H) (x : (M.choice h).X) := D × (M.extra h x).X
abbrev Strategy (n : ℕ) := ∀ h, Reply D (M.memory h).X n

def fee (h : H) := edge (M.memory h).X D (M.fresh h)

def balance (h : H) := M.credit h - M.fee h

def observe (R : M.Strategy n) (h : H) (x : (M.choice h).X) :
    Reply D (M.Output h x) n :=
  (M.after h x).run (fun y => R (M.step h x y))

def initial (b : Bool) (h : H) (x : (M.choice h).X) : Reply D (M.Output h x) 0 :=
  Reply.finish (if M.go h x then 0 else reward (M.approve h x) b)

def choose (R : M.Strategy n) (b : Bool) (h : H) (x : (M.choice h).X) :
    Reply D (M.Output h x) (n+1) :=
  if M.go h x then Reply.next 1 (M.observe R h x)
  else Reply.finish (reward (M.approve h x) b)

def truncated (b : Bool) : ∀ n, M.Strategy n
  | 0 => fun h => (M.before h).run (M.initial b h)
  | n+1 => fun h => (M.before h).run (M.choose (truncated b n) b h)

def action (b : Bool) : ∀ n h, (x : (M.choice h).X) → Reply D (M.Output h x) n
  | 0 => M.initial b
  | n+1 => M.choose (M.truncated b n) b

theorem run_action (b : Bool) (n : ℕ) (h : H) :
    M.truncated b n h = (M.before h).run (M.action b n h) := by cases n <;> rfl

def logbook (h : H) (P : M.State h) (J : Mat (D × D)) (n : ℕ) : Ledger :=
  fun b => M.truncated b n h P (fun _ => J)

#print axioms run_action
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
