import StopBridgeRouteBalance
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


structure Experiment (D H : Type) [Fintype D] [DecidableEq D] where
  loop : Loop D H
  core : loop.Core
  measured : loop.Measured
  root : H
  fresh : loop.fresh root = true
  initial : loop.State root
  positive : initial.PosSemidef
  unit : initial.trace = 1
  halt : Tendsto (done (loop.logbook root initial (choiOp 1))) atTop (𝓝 1)

def Campaign.raw (U : Campaign D H cap S) : Experiment D H :=
  ⟨U.loop,U.legal.core,U.measured,U.root,U.fresh,U.initial,U.positive,U.unit,U.halt⟩

namespace Experiment
variable (U : Experiment D H)

def book (J : Mat (D × D)) := U.loop.logbook U.root U.initial J

def approval (J : Mat (D × D)) (n : ℕ) := (U.book J n true).1

def rejection (J : Mat (D × D)) (n : ℕ) := (U.book J n false).1

def cost (n : ℕ) := (U.book (choiOp 1) n true).2

def Hard (n : ℕ) := ∀ J, Channel J → done (U.book J) n = 1

def Correct (A : Mat (D × D) → Prop) (p η : ℝ) :=
  Tendsto (U.approval (choiOp 1)) atTop (𝓝 p) ∧
    ∀ J, A J → ∃ q, 1-η ≤ q ∧ Tendsto (U.rejection J) atTop (𝓝 q)

def Capped (k : ℕ) (S : ℝ) := U.loop.Cap U.root k S

variable {U}

namespace Capped
variable (hc : U.Capped k S)
include hc

theorem nonneg : 0 ≤ S := (hc U.root .start U.fresh).nonneg

theorem route : U.loop.Route U.root k S := ⟨U.core,U.measured,hc⟩

theorem valid (hj : Channel J) : Coherent (U.book J) :=
  hc.route.coherent U.fresh U.positive U.unit hj

def stream (hc : U.Capped k S) : Stream D where
  book := U.book
  valid _ hj := hc.valid hj
  halt := U.halt

theorem sequential : hc.stream.law.Sequential k S := by
  refine hc.stream.sequential (fun n => ?_) hc.nonneg
  exact ⟨_,inferInstance,inferInstance,U.initial,_,hc.route.reduced U.fresh true n,
    U.positive,U.unit,fun _ _ => rfl⟩

theorem truncates : hc.stream.law.Truncates k S := hc.sequential.truncates hc.nonneg

#print axioms valid
#print axioms sequential
#print axioms truncates
end Capped
end Experiment
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
