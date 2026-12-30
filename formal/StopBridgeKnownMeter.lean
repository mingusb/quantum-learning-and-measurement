import StopBridgeKnownSend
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

open Phase.Certification.Finite
variable {T₁ V₁ : Mat D} {T₂ : Mat B} {K₁ : Fin n → Mat (D × D)}

open Operation
variable {B₁ : Register} {Y₁ : Events} {C₁ : Y₁.X → Register}
  {M₁ : Instrument B₁ Y₁ C₁} {V₂ : Mat B₁.X}


def rewire (W : Mat B₁.X) (M : Instrument B₁ Y₁ C₁) : Instrument B₁ Y₁ C₁ where
  rank := M.rank
  finite := M.finite
  factors x i := M.factors x i * W

theorem rewire_pass (W : Mat B₁.X) (M : Instrument B₁ Y₁ C₁) (x : Y₁.X) (P : Mat B₁.X) :
    pass ((rewire W M).factors x) P = pass (M.factors x) (push W P) := by
  exact sum_congr rfl fun i _ => Engine.push_mul (M.factors x i) W P

theorem rewire_effect (W : Mat B₁.X) (M : Instrument B₁ Y₁ C₁) (x : Y₁.X) :
    effect ((rewire W M).factors x) = Wᴴ * effect (M.factors x) * W := by
  simp only [effect,Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [rewire,conjTranspose_mul,Matrix.mul_assoc]

theorem rewire_valid (hv : V₂ᴴ * V₂ = 1) (hm : M₁.Valid) : (rewire V₂ M₁).Valid := by
  let A := ContinuousLinearMap.mulLeftRight ℝ (Mat B₁.X) V₂ᴴ V₂
  have he (x : Y₁.X) : effect ((rewire V₂ M₁).factors x) = A (effect (M₁.factors x)) :=
    rewire_effect _ _ _
  constructor
  · simp only [he]
    exact A.integrable_comp hm.integrable
  simp only [he]
  rw [A.integral_comp_comm hm.integrable,hm.total]
  simpa [A] using hv

#print axioms rewire_pass
#print axioms rewire_effect
#print axioms rewire_valid
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
