import StopBridgeAdjacent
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


omit [∀ x, DecidableEq (C₀ x)] in
theorem transfer_mass (hi : Integrable (fun x => effect (N₀ x)) μ)
    (he : (∫ x, effect (N₀ x) ∂μ) = 1) (P : Mat B) :
    (∫ x, (pass (N₀ x) P).trace.re ∂μ) = P.trace.re := by
  have h : IsLinearMap ℝ (fun M : Mat B => (M * P).trace.re) := by
    constructor <;> intros <;> simp [Matrix.add_mul]
  let T := LinearMap.toContinuousLinearMap (IsLinearMap.mk' _ h)
  have ht := T.integral_comp_comm hi
  rw [he] at ht
  simp only [trace_pass]
  refine ht.trans ?_
  change ((1:Mat B) * P).trace.re = _
  rw [Matrix.one_mul]

omit [∀ x, DecidableEq (C₀ x)] in
theorem Adjacent.transfer {L R : Ω → Ledger}
    (hi : Integrable (fun x => effect (N₀ x)) μ) (he : (∫ x, effect (N₀ x) ∂μ) = 1)
    (hl : ∀ b, Integrable (fun x => L x b) μ) (hr : ∀ b, Integrable (fun x => R x b) μ)
    (h : ∀ᵐ x ∂μ, Adjacent (pass (N₀ x) P).trace.re (L x) (R x)) :
    Adjacent P.trace.re (fun b => ∫ x, L x b ∂μ) (fun b => ∫ x, R x b ∂μ) := by
  rw [← transfer_mass hi he P]
  exact Adjacent.average hl hr (Reply.pass_mass P hi) h

#print axioms transfer_mass
#print axioms Adjacent.transfer
end Sequential
end Cuts
end Phase.Certification.Integrated
