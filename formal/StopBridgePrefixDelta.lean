import StopBridgeAdjacentTransfer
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
variable {f : ℕ → Ledger}


structure Coherent (f : ℕ → Ledger) : Prop where
  first : ∀ b, 0 ≤ (f 0 b).1
  free : (f 0 true).2 = 0
  next : ∀ n, Adjacent 1 (f n) (f (n+1))

def done (f : ℕ → Ledger) (n : ℕ) := (f n true).1 + (f n false).1

def delta (F : ℕ → ℝ) : ℕ → ℝ
  | 0 => F 0
  | n+1 => F (n+1) - F n

def permitted (f : ℕ → Ledger) := delta (fun n => (f n true).1)

def ending (f : ℕ → Ledger) := delta (done f)

theorem sum_delta (F : ℕ → ℝ) (n : ℕ) : ∑ i ∈ range (n+1), delta F i = F n := by
  induction n with
  | zero => simp [delta]
  | succ n ih =>
    rw [sum_range_succ,ih,delta]
    ring

namespace Coherent

variable (h : Coherent f)
include h

theorem nonnegative (n : ℕ) : 0 ≤ permitted f n := by
  cases n with
  | zero => exact h.first true
  | succ n => exact sub_nonneg.mpr ((h.next n).1 true)

theorem included (n : ℕ) : permitted f n ≤ ending f n := by
  cases n with
  | zero => exact le_add_of_nonneg_right (h.first false)
  | succ n =>
    rw [permitted,ending,delta,delta,done,done]
    linarith only [(h.next n).1 false]

theorem ending_pos (n : ℕ) : 0 ≤ ending f n := (h.nonnegative n).trans (h.included n)

theorem incomplete (n : ℕ) : done f n ≤ 1 := by
  unfold done
  linarith only [(h.next n).2.1,(h.next n).2.2]

theorem bounded (n : ℕ) : ∑ i ∈ range n, ending f i ≤ 1 := by
  cases n with
  | zero => simp
  | succ n => rw [ending,sum_delta];exact h.incomplete n

#print axioms nonnegative
#print axioms bounded
end Coherent
end Sequential
end Cuts
end Phase.Certification.Integrated
