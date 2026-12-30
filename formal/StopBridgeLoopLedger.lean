import StopBridgeLoopReduce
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


variable {Q : Mat (M.Output h x)}

def conditional (M : Loop D H) (h : H) (x : (M.choice h).X)
    (Q : Mat (M.Output h x)) (J : Mat (D × D)) (n : ℕ) : Ledger := fun b =>
  M.action b n h x Q (fun _ => J)

def future (M : Loop D H) (h : H) (x : (M.choice h).X)
    (Q : Mat (M.Output h x)) (J : Mat (D × D)) (n : ℕ) : Ledger := fun b =>
  M.observe (M.truncated b n) h x Q (fun _ => J)

theorem stop_eq (hg : M.go h x = false) (Q : Mat (M.Output h x)) (J : Mat (D × D)) (n : ℕ) :
    M.conditional h x Q J n = ended Q.trace.re (M.approve h x) := by
  funext b
  cases n <;> simp [conditional,action,initial,choose,hg,Reply.finish,ended]

theorem go_zero (hg : M.go h x = true) (Q : Mat (M.Output h x)) (J : Mat (D × D)) :
    M.conditional h x Q J 0 = 0 := by
  funext b
  simp [conditional,action,initial,hg,Reply.finish]

theorem go_succ (hg : M.go h x = true) (Q : Mat (M.Output h x)) (J : Mat (D × D)) (n : ℕ) :
    M.conditional h x Q J (n+1) = paid Q.trace.re (M.future h x (send J Q) J n) := by
  funext b
  simp [conditional,action,choose,hg,Reply.next,paid,future,push,Fin.tail_def]

#print axioms stop_eq
#print axioms go_zero
#print axioms go_succ
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
