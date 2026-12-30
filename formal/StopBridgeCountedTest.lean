import StopBridgeCountedResponse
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

open Loop

namespace Board
variable {M : Board D} {h : M.History} {x : M.Choice h} {y : M.Result h x}
  {P : M.State h} {Q : M.Output h x}


def book (M : Board D) (h : M.History) (P : M.State h) (J : Mat (D × D))
    (n : ℕ) : Ledger := fun b => M.run b n h P (fun _ => J)

theorem Lawful.book_eq (hv : M.Lawful) (hp : P.PosSemidef) (hj : Channel J) :
    M.book h P J = M.loop.logbook h P J := by
  funext n b
  exact hv.value b hp (fun _ => hj)

structure Trial (T : Mat D) where
  board : Board D
  valid : board.Lawful
  root : board.History
  fresh : board.fresh root = true
  initial : board.State root
  positive : initial.PosSemidef
  unit : initial.trace = 1
  halt : Tendsto (done (board.book root initial (choiOp T))) atTop (𝓝 1)

namespace Trial
variable {T : Mat D} (R : Trial T)

def test (ht : Tᴴ * T = 1) : Known.Test T R.board.History where
  loop := R.board.loop
  core := R.valid.1.core
  measured := R.valid.2
  root := R.root
  fresh := R.fresh
  initial := R.initial
  positive := R.positive
  unit := R.unit
  halt := by
    rw [← R.valid.book_eq R.positive (unitary_channel T ht)]
    exact R.halt

def record (J : Mat (D × D)) := R.board.book R.root R.initial J

def expected := ∑' n : ℕ, ENNReal.ofReal ((n:ℝ) * ending (R.record (choiOp T)) n)

def Correct (A : Mat (D × D) → Prop) (p η : ℝ) :=
  Tendsto (fun n => (R.record (choiOp T) n true).1) atTop (𝓝 p) ∧
    ∀ J, A J → ∃ q, 1-η ≤ q ∧ Tendsto (fun n => (R.record J n false).1) atTop (𝓝 q)

theorem record_eq (ht : Tᴴ * T = 1) (hj : Channel J) :
    R.record J = (R.test ht).book J :=
  R.valid.book_eq R.positive hj

theorem expected_eq (ht : Tᴴ * T = 1) : R.expected = (R.test ht).expected := by
  rw [expected,Known.Test.expected,R.record_eq ht (unitary_channel _ ht)]

theorem correct_iff (ht : Tᴴ * T = 1) {A : Mat (D × D) → Prop} (ha : Physical A) :
    R.Correct A p η ↔ (R.test ht).Correct A p η := by
  rw [Correct,Known.Test.Correct,R.record_eq ht (unitary_channel _ ht)]
  refine and_congr Iff.rfl (forall_congr' fun J => forall_congr' fun hJ => ?_)
  rw [R.record_eq ht (ha _ hJ)]
  rfl

#print axioms record_eq
#print axioms expected_eq
#print axioms correct_iff
end Trial
end Board
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
