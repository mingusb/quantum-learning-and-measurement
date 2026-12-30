import StopBridgeRouteStretch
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


def clear (M : Loop D H) (h : H) := M.fresh h || decide (Fintype.card (M.memory h).X = 1)

theorem clear_fresh (hf : M.fresh h = true) : M.clear h = true := by
  simp [clear,hf]

theorem Core.clear_next (l : M.Core) (hx : (M.choice h).good x) (hg : M.go h x = true)
    (hy : (M.record h x).good y) (hc : M.clear (M.step h x y) = true) :
    Fintype.card (M.memory (M.step h x y)).X = 1 := by
  rw [clear,Bool.or_eq_true,decide_eq_true_eq] at hc
  exact hc.elim (l.reset h x hx hg y hy) id

theorem Core.clear_allowed (l : M.Core) (hx : (M.choice h).good x) (hg : M.go h x = true) :
    M.clear h = true ∨ 2 ≤ Fintype.card (M.memory h).X := by
  have ht := Fintype.card_pos_iff.mpr (l.ready h x hx hg).1
  rw [clear,Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem level_fee (M : Loop D H) (h : H) :
    Bits.levels (Fintype.card D) (M.width h) = M.fee h := by
  cases hf : M.fresh h <;> simp [width,fee,edge,hf,Bits.levels]

theorem clear_fee (M : Loop D H) (h : H) :
    edge (M.memory h).X D (M.clear h) = M.fee h := by
  by_cases he : Fintype.card (M.memory h).X = 1
  · simp [edge,fee,he]
  simp [fee,clear,he]

def spend (t : ℕ → ℝ) (xs : List ℕ) : ℝ := (xs.map t).sum

@[simp] theorem spend_nil (t : ℕ → ℝ) : spend t [] = 0 := rfl

@[simp] theorem spend_cons (t : ℕ → ℝ) (i : ℕ) (xs : List ℕ) :
    spend t (i::xs) = t i + spend t xs := by simp [spend]

def level (D : Type) [Fintype D] (b : ℕ) : ℝ := Bits.levels (Fintype.card D) b

theorem charge_width (M : Loop D H) (h : H) : level D (M.width h) = M.fee h := by
  rw [level,level_fee]

def Cover (M : Loop D H) (k : ℕ) (h : H) (s : ℝ) :=
  ∀ cuts, M.Stretch h cuts → spend (level D) cuts ≤ s ∧
    ∀ j ∈ cuts, Bits.levels (Fintype.card D) j ≤ k

def Cap (M : Loop D H) (root : H) (k : ℕ) (S : ℝ) :=
  ∀ h, M.Live root h → M.fresh h = true → M.Cover k h S

#print axioms Core.clear_next
#print axioms Core.clear_allowed
#print axioms clear_fee
#print axioms charge_width
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
