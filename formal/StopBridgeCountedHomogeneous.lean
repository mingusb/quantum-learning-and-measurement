import StopBridgeCountedFinite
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

namespace Atomic
variable {Y Z : Type} [Fintype Y] [Fintype Z]
  [DecidableEq Y] [DecidableEq Z]

variable {X : Type} [Fintype X] {label : X → I}
  {W₀ : ∀ x, Matrix (C (label x)).X B.X ℂ}


theorem fold (hv : Complete W₀) (P : Mat B.X)
    (Q : ∀ x, Mat (C (label x)).X → ℝ × ℝ)
    (hr : ∀ x (c : ℝ) R, Q x (c • R) = c • Q x R) :
    (read label W₀ hv).value (fun y => Q y.1) P = ∑ x : X, Q x (push (W₀ x) P) := by
  change (∑' x : X, ∫ y : Unit, Q x (Records.forward P ((sector (W₀ x)).density y))
    ∂(sector (W₀ x)).mass) = _
  rw [tsum_fintype]
  exact sum_congr rfl fun x _ => collapse_value (W₀ x) P (Q x) (fun c _ R => hr x c R)

theorem fold_congr (hv : Complete W₀) (P : Mat B.X)
    (F : (read label W₀ hv).Values) (Q : ∀ x, Mat (C (label x)).X → ℝ × ℝ)
    (hr : ∀ x (c : ℝ) R, Q x (c • R) = c • Q x R)
    (hf : ∀ x R, F ⟨x,()⟩ R = Q x R) :
    (read label W₀ hv).value F P = ∑ x : X, Q x (push (W₀ x) P) := by
  have he : F = fun y : (read label W₀ hv).Event => Q y.1 := by
    funext y R
    rcases y with ⟨x,⟨⟩⟩
    exact hf x R
  rw [he]
  exact fold hv P Q hr

theorem effect_family (hv : Complete W₀) :
    (read label W₀ hv).operation.Valid :=
  Readout.valid _

#print axioms fold
#print axioms fold_congr
end Atomic
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
