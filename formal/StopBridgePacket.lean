import StopBridgeImageKernel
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

namespace Loop
variable {M : Loop D H} {h : H} {x : (M.choice h).X} {P : M.State h}


structure Entry (M : Loop D H) where
  history : H
  state : M.State history

structure Packet (M : Loop D H) where
  history : H
  choice : (M.choice history).X
  state : Mat (M.Output history choice)

def first (e : Entry M) (x : (M.choice e.history).X) : Packet M :=
  ⟨e.history,x,(M.before e.history).part e.state x⟩

def second (p : Packet M) (y : (M.record p.history p.choice).X) : Entry M :=
  ⟨M.step p.history p.choice y,(M.after p.history p.choice).part p.state y⟩

def device (J : Mat (D × D)) (p : Packet M) : Packet M :=
  ⟨p.history,p.choice,send J p.state⟩

variable [MeasurableSpace (Entry M)] [MeasurableSpace (Packet M)]

structure Observable (M : Loop D H) [MeasurableSpace (Entry M)] [MeasurableSpace (Packet M)] : Prop where
  before : Transition (fun e : Entry M => M.choice e.history) first
  after : Transition (fun p : Packet M => M.record p.history p.choice) second
  send : ∀ J, Channel J → Measurable (device J (M := M))
  go : MeasurableSet {p : Packet M | M.go p.history p.choice = true}
  accept : Measurable (fun p : Packet M => M.approve p.history p.choice)
  trace : Measurable (fun p : Packet M => p.state.trace.re)

def score (b : Bool) (p : Packet M) := ended p.state.trace.re (M.approve p.history p.choice) b

theorem Observable.score (hs : Observable M) (b : Bool) :
    Measurable (Loop.score b (M := M)) := by
  have hr : Measurable (fun p : Packet M => reward (M.approve p.history p.choice) b) := by
    cases b
    · exact hs.accept.const_sub 1
    · exact hs.accept
  exact hs.trace.smul (hr.prodMk measurable_const)

def eval (R : M.Strategy n) (K : Fin n → Mat (D × D)) (e : Entry M) :=
  R e.history e.state K

def evaluate (G : ∀ h x, Reply D (M.Output h x) n) (K : Fin n → Mat (D × D))
    (p : Packet M) := G p.history p.choice p.state K

theorem Observable.input (hs : Observable M) (b : Bool) (K : Fin 0 → Mat (D × D)) :
    Measurable (evaluate (M.initial b) K) := by
  have he : evaluate (M.initial b) K = fun p : Packet M =>
      if M.go p.history p.choice then (0:ℝ × ℝ) else Loop.score b p := by
    funext p
    simp only [evaluate,initial,Reply.finish,Loop.score,ended]
    split <;> simp
  rw [he]
  exact Measurable.ite hs.go measurable_const (hs.score b)

#print axioms Observable.score
#print axioms Observable.input
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
