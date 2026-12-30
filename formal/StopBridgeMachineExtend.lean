import StopBridgeMachineStep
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



namespace Engine
variable {fresh : Bool} {s : ℝ} {F' : Flow D (D × E) Y}
  {Y' : I → Type} [∀ i, Fintype (Y' i)] {P' : ∀ i, Flow D (L' i) (Y' i)}
  {M' : Matrix Y B ℂ} {u₀ : Col B} {G₀ : ∀ y, Run D (Z y)}

variable {v₀ : Y → Value D} {v₁ v₂ : Value D} {P₁ P₂ : Response D B}

variable {P₀ C₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}

namespace Machine
open Sequential
variable {X₁ : Type} [Fintype X₁] {B₁ : Register} {C₁ : X₁ → Register}
  {V₁ : ∀ x : X₁, Matrix (C₁ x).X B₁.X ℂ}

variable {H₀ H₁ : Type} {r₁ : Meter} {slots₀ : H₀ → Meter} {g₁ : Gate D H₀ r₁ slots₀}
  {M₀ : Graph D} {h₀ : M₀.H} {V₀ : Value D}

namespace Graph
variable {M : Graph D} {g : Gate D M.H r₁ M.slots} {N : X₁ → Graph D}


def addSlot (M : Graph D) (r : Meter) : Option M.H → Meter
  | none => r
  | some h => M.slots h

def attach (M : Graph D) {r : Meter} (g : Gate D M.H r M.slots) : Graph D where
  H := Option M.H
  finite := inferInstance
  slots := addSlot M r
  gate
    | none => Gate.map (slots:=addSlot M r) some g
    | some h => Gate.map (slots:=addSlot M r) some (M.gate h)

theorem Good.attach (hh : M.Good cap S) (hg : g.Good cap S) : (M.attach g).Good cap S := by
  rintro (_|h)
  · exact Gate.map_good (slots:=addSlot M r₁) (g:=g) some hg
  exact Gate.map_good (slots:=addSlot M r₁) (g:=M.gate h) some (hh h)

theorem attach_eval (M : Graph D) {r : Meter} (g : Gate D M.H r M.slots)
    (n : ℕ) (h : M.H) (P : Mat (M.slots h).cell.X) (J : Mat (D × D)) (b : Bool) :
    (M.attach g).eval n (some h) P J b = M.eval n h P J b := by
  induction n generalizing h with
  | zero => exact ((M.attach g).first (some h) P J b).trans (M.first h P J b).symm
  | succ n ih =>
    refine ((M.attach g).step n (some h) P J b).trans (Eq.trans ?_ (M.step n h P J b).symm)
    refine sum_congr rfl fun x _ => ?_
    let Q := push ((M.gate h).encode x) P
    change (M.attach g).future n (some h) x Q J b = M.future n h x Q J b
    unfold future
    by_cases hx : (M.gate h).go x = true
    · have hx' : ((M.attach g).gate (some h)).go x = true := hx
      rw [ite_eq_left hx',ite_eq_left hx]
      exact congrArg (· + Q.trace.re • tick 1)
        (sum_congr rfl fun y _ => ih ((M.gate h).next x y)
          (push ((M.gate h).decode x y) (send J Q)))
    have hx' : ¬ ((M.attach g).gate (some h)).go x = true := hx
    rw [ite_eq_right hx',ite_eq_right hx]
    rfl

#print axioms Good.attach
#print axioms attach_eval
end Graph
end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
