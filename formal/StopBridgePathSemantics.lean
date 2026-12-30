import StopBridgePathFinish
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

variable {l : Limit} {U : Experiment D H}


theorem Ends.matching (he : M.Ends h n) (P : M.State h) (J : Mat (D × D)) :
    M.logbook h P J n = M.logbook h P J (n+1) := by
  induction n generalizing h with
  | zero =>
    refine match_action (fun x Q => ?_) _
    rw [stop_eq (he.zero x),stop_eq (he.zero x)]
  | succ n ih =>
    refine match_action (fun x Q => ?_) _
    cases hg : M.go h x with
    | false => rw [stop_eq hg,stop_eq hg]
    | true =>
      rw [go_succ hg,go_succ hg]
      exact congrArg (paid Q.trace.re)
        (match_future (fun y => ih (he.tail hg y)) (send J Q))

def Experiment.By (U : Experiment D H) (n : ℕ) := U.loop.Ends U.root n

theorem Experiment.By.hard (he : U.By n) : U.Hard n := by
  intro J hj
  have heq : U.book J n = U.book J (n+1) := Ends.matching he U.initial J
  have ht := ((U.valid hj).next n).2.2
  rw [← heq] at ht
  exact add_left_cancel ht

#print axioms Ends.matching
#print axioms Experiment.By.hard
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
