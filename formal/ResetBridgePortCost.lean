import ResetBridgePortOrder
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Compete

open QuantumLearning.CombFactor
open scoped Kronecker

variable {F : ℝ → Mat n} {H K A B U : Mat n} {u : ℂ}
variable {P : List Port} {a : Port} {s r : ℝ}
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
variable {i j : O}
open Fit

variable {L : Set (List ℕ)} {l : List ℕ}
variable {R N M : ℕ} {ξ ε : ℝ} {Q : Eval n (Model V)}

def budgets (V : Submodule ℝ (Mat n)) (L : Set (List ℕ)) (R : ℕ) (ε ξ : ℝ) : Set ℕ :=
  {N | ∃ Q, Strategy V R (Model V) N Q ∧ Success V L ε ξ Q}

def presetBudgets (V : Submodule ℝ (Mat n)) (L : Set (List ℕ)) (R : ℕ) (ε ξ : ℝ) : Set ℕ :=
  {N | ∃ Q, Strategy V R (Model V) N Q ∧ ClassicalFit V L ε ξ Q}

def minimax (V : Submodule ℝ (Mat n)) (L : Set (List ℕ)) (R : ℕ) (ε ξ : ℝ) : ℕ :=
  sInf (budgets V L R ε ξ)

def classicalMinimax (V : Submodule ℝ (Mat n)) (L : Set (List ℕ)) (R : ℕ) (ε ξ : ℝ) : ℕ :=
  sInf (presetBudgets V L R ε ξ)

omit [Nonempty n] in
theorem broad_success (h : Lab V R N Q) (hs : Success V L ε ξ Q) :
    N ∈ budgets V L R ε ξ := by
  obtain ⟨U,hu,he⟩ := broad h
  exact ⟨U,hu,fun X hx => by rw [he X hx];exact hs X hx⟩

omit [Nonempty n] [Fintype n] in
lemma Strategy.longer (h : Strategy V R (Model V) N Q) (hr : R ≤ M) :
    Strategy V M (Model V) N Q := by
  induction h with
  | endAt a => exact .endAt a
  | stage hk hg hc _ ih => exact .stage (hk.trans hr) hg hc ih

omit [Nonempty n] in
theorem budgets_subset : budgets V L R ε ξ ⊆ presetBudgets V L R ε ξ := by
  rintro N ⟨Q,hq,hs⟩
  exact ⟨Q,hq,classical_of_success hq hs⟩

omit [Nonempty n] in
lemma cheapest (h : (budgets V L R ε ξ).Nonempty) :
    minimax V L R ε ξ ∈ budgets V L R ε ξ ∧
    classicalMinimax V L R ε ξ ∈ presetBudgets V L R ε ξ ∧
    classicalMinimax V L R ε ξ ≤ minimax V L R ε ξ :=
  ⟨Nat.sInf_mem h,Nat.sInf_mem (h.mono budgets_subset),
    Nat.sInf_le (budgets_subset (Nat.sInf_mem h))⟩

def lowerFactor (ξ : ℝ) := (1-2*ξ)^2/8192

def upperFactor (V : Submodule ℝ (Mat n)) (ξ : ℝ) := (multiplier (ξ/2) * dim V)^2 + 2

lemma lower_positive (hξ : ξ < 1/2) : 0 < lowerFactor ξ :=
  div_pos (sq_pos_of_pos (by linarith)) (by norm_num)

omit [Fintype n] [DecidableEq n] [Nonempty n] in
lemma upper_positive (V : Submodule ℝ (Mat n)) (ξ : ℝ) : 0 < upperFactor V ξ := by
  unfold upperFactor
  positivity

structure Sharp (V : Submodule ℝ (Mat n)) (L : Set (List ℕ)) (R : ℕ) (ε ξ w : ℝ) : Prop where
  achieved : minimax V L R ε ξ ∈ budgets V L R ε ξ
  preset : classicalMinimax V L R ε ξ ∈ presetBudgets V L R ε ξ
  lower : lowerFactor ξ * w / ε^2 ≤ classicalMinimax V L R ε ξ
  middle : classicalMinimax V L R ε ξ ≤ minimax V L R ε ξ
  upper : (minimax V L R ε ξ:ℝ) ≤ upperFactor V ξ * w / ε^2

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.broad_success
#print axioms QuantumLearning.Reset.Reuse.Compete.cheapest
#print axioms QuantumLearning.Reset.Reuse.Compete.lower_positive
#print axioms QuantumLearning.Reset.Reuse.Compete.upper_positive
