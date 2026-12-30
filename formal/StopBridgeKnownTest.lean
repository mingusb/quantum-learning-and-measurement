import StopBridgeKnownReduction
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

open Phase.Certification.Finite
variable {T₁ V₁ : Mat D} {T₂ : Mat B} {K₁ : Fin n → Mat (D × D)}

namespace Known
variable {T V W : Mat D} {A B : Mat (D × D) → Prop} {l : Limit} {perfect : Bool}


structure Test (T : Mat D) (H : Type) where
  loop : Loop D H
  core : loop.Core
  measured : loop.Measured
  root : H
  fresh : loop.fresh root = true
  initial : loop.State root
  positive : initial.PosSemidef
  unit : initial.trace = 1
  halt : Tendsto (done (loop.logbook root initial (choiOp T))) atTop (𝓝 1)

def identity (U : Experiment D H) : Test (1:Mat D) H :=
  ⟨U.loop,U.core,U.measured,U.root,U.fresh,U.initial,U.positive,U.unit,U.halt⟩

def experiment (U : Test (1:Mat D) H) : Experiment D H :=
  ⟨U.loop,U.core,U.measured,U.root,U.fresh,U.initial,U.positive,U.unit,U.halt⟩

namespace Test
variable (U : Test T H)

def book (J : Mat (D × D)) := U.loop.logbook U.root U.initial J

def approval (J : Mat (D × D)) (n : ℕ) := (U.book J n true).1

def rejection (J : Mat (D × D)) (n : ℕ) := (U.book J n false).1

def cost (n : ℕ) := (U.book (choiOp T) n true).2

def By (n : ℕ) := U.loop.Ends U.root n

def Literal (l : Limit) := ∀ h, U.loop.Hit U.root h → U.loop.fresh h = true →
  ∀ cuts, U.loop.Walk h cuts → l.Fits D cuts

def Width (b : ℕ) :=
  ∀ h, U.loop.Hit U.root h → ∀ x, U.loop.go h x = true → U.loop.width h ≤ b

def Correct (A : Mat (D × D) → Prop) (p η : ℝ) :=
  Tendsto (U.approval (choiOp T)) atTop (𝓝 p) ∧
    ∀ J, A J → ∃ q, 1-η ≤ q ∧ Tendsto (U.rejection J) atTop (𝓝 q)

end Test

namespace Reduction
variable (h₀ : Reduction T W V A B)

def pull (U : Test W H) : Test T H where
  loop := U.loop.post V
  core := U.core.post h₀.valid
  measured := U.measured.post h₀.valid
  root := U.root
  fresh := U.fresh
  initial := U.initial
  positive := U.positive
  unit := U.unit
  halt := by
    rw [post_logbook,h₀.target]
    exact U.halt

theorem book (U : Test W H) (J : Mat (D × D)) :
    (h₀.pull U).book J = U.book (channelTarget V J) :=
  post_logbook U.loop V U.root U.initial J

theorem target_book (U : Test W H) :
    (h₀.pull U).book (choiOp T) = U.book (choiOp W) := by rw [h₀.book,h₀.target]

#print axioms book
#print axioms target_book
end Reduction
end Known
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
