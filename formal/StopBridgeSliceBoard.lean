import StopBridgeSliceReadout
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
namespace Slice

variable {H : Type} {M : Loop D H} {h : H} {x : (M.choice h).X}
  {P : M.State h} {Q : Mat (M.Output h x)} {b : Bool}
  {T : Mat D} {A : Mat (D × D) → Prop} {l : Limit} {perfect : Bool}
  {U : Known.Test T H} {R : Board.Trial T} {w₀ : Option ℕ}


namespace Program
variable (W : Program M b)
variable {j : Point H} {i : W.Input j}

def board : Board D where
  index := Point H
  cell := cells M
  history _ := Unit
  port := Ports M
  extra := extra M
  fresh a := M.fresh a.1.2
  before a := W.input a.1
  go a x := W.used a.1 x.1
  payment a x := W.payment a.1 x.1
  after a x := W.output a.1 x.1
  next _ _ _ := ()

def up (j : Point H) : W.board.History := ⟨j,()⟩

theorem down (a : W.board.History) : W.up a.1 = a := by
  rcases a with ⟨j,⟨⟩⟩
  rfl

theorem next (a : W.board.History) (u : W.board.Choice a) (hg : W.board.go a u = true)
    (v : W.board.Result a u) :
    ∃ z : (M.record a.1.2 (W.choose a.1 u.1)).X,
      (M.record a.1.2 (W.choose a.1 u.1)).good z ∧
      (W.board.step a u v).1 = W.toPoint a.1 u.1 z := by
  have ha := W.use_active (j:=a.1) (i:=u.1) hg
  obtain ⟨z,hz⟩ := W.reaches ha v
  exact ⟨_,(W.past _ _ ha).good z,hz⟩

theorem clock (a : W.board.History) (u : W.board.Choice a) (hg : W.board.go a u = true)
    (v : W.board.Result a u) :
    (W.board.step a u v).1.1 + 1 = a.1.1 := by
  obtain ⟨z,_,hz⟩ := W.next a u hg v
  rw [hz]
  exact Nat.sub_add_cancel (W.use_pos (j:=a.1) (i:=u.1) hg)

theorem proper : W.board.Proper where
  reward a u _ _ := W.payment_valid a.1 u.1
  ready a u _ hg := W.ready.core.ready _ _ (W.choice_good a.1 u.1)
    (W.use_active (j:=a.1) (i:=u.1) hg)
  reset a u _ hg v _ hf := by
    obtain ⟨z,hz,hze⟩ := W.next a u hg v
    change M.fresh (W.board.step a u v).1.2 = true at hf
    change Fintype.card (M.memory (W.board.step a u v).1.2).X = 1
    rw [hze] at hf ⊢
    exact W.ready.core.reset _ _ (W.choice_good a.1 u.1)
      (W.use_active (j:=a.1) (i:=u.1) hg) _ hz hf

#print axioms next
#print axioms clock
#print axioms proper
end Program
end Slice
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
