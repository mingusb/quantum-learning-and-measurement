import StopBridgeSliceAdmissible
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

structure Program (M : Loop D H) (b : Bool) where
  ready : Ready M
  base : H
  basis : (M.memory base).X
  front : ∀ n h, Draw (M.before h) (M.action b n h)
  back : ∀ n h x, (M.choice h).good x → M.go h x = true →
    Draw (M.after h x) (fun y => M.truncated b n (M.step h x y))

def Ready.program (d₀ : Ready M) (b : Bool) (h : H) (i : (M.memory h).X) : Program M b where
  ready := d₀
  base := h
  basis := i
  front n j := (d₀.first b n j).some
  back n _ _ hx hg := (d₀.second b n hx hg).some

abbrev Point (H : Type) := ℕ × H

def cells (M : Loop D H) (j : Point H) := M.memory j.2


namespace Program
variable (W : Program M b)


abbrev Input (j : Point H) := (W.front j.1 j.2).Key

def choose (j : Point H) (i : W.Input j) := (W.front j.1 j.2).slot i

theorem choice_good (j : Point H) (i : W.Input j) :
    (M.choice j.2).good (W.choose j i) := (W.front j.1 j.2).good i

def active (j : Point H) (i : W.Input j) := M.go j.2 (W.choose j i)

def used (j : Point H) (i : W.Input j) := decide (0 < j.1) && W.active j i

def payment (j : Point H) (i : W.Input j) :=
  if W.active j i then (if b then (0:ℝ) else 1) else M.approve j.2 (W.choose j i)

theorem use_active {j : Point H} {i : W.Input j} (hg : W.used j i = true) :
    W.active j i = true := (Bool.and_eq_true_iff.mp hg).2

theorem use_pos {j : Point H} {i : W.Input j} (hg : W.used j i = true) :
    0 < j.1 := of_decide_eq_true (Bool.and_eq_true_iff.mp hg).1

theorem payment_valid (j : Point H) (i : W.Input j) :
    W.payment j i ∈ Set.Icc (0:ℝ) 1 := by
  rw [payment]
  split
  · split <;> simp
  exact W.ready.core.reward _ _ (W.choice_good j i) (Bool.eq_false_iff.mpr (by assumption))

theorem stopped (j : Point H) (i : W.Input j) :
    reward (W.payment j i) b =
      if W.active j i then 0 else reward (M.approve j.2 (W.choose j i)) b := by
  rw [payment]
  split
  · cases b <;> simp [reward]
  rfl

#print axioms use_pos
#print axioms payment_valid
#print axioms stopped
end Program
end Slice
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
