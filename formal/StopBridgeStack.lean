import StopBridgeSectorResponse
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

namespace Prepare
variable [DecidableEq I] {R₀ : I → Matrix (D × E) B ℂ}


def stack (M : I → Matrix (D × E) B ℂ) : Matrix (D × E × I) B ℂ :=
  Matrix.of fun ⟨d,e,i⟩ b => M i (d,e) b

def extract (D E : Type) [DecidableEq D] [DecidableEq E] (i : I) :
    Matrix (D × E) (D × E × I) ℂ :=
  Matrix.of fun ⟨d,e⟩ x => if (d,e,i) = x then 1 else 0

omit [DecidableEq B] [Fintype B] in
theorem extract_mul (i : I) (V : Matrix (D × E × I) B ℂ) (d : D) (e : E) (b : B) :
    (extract D E i * V) (d,e) b = V (d,e,i) b := by
  simp [extract,Matrix.mul_apply]

omit [DecidableEq B] [Fintype B] in
theorem extract_stack (M : I → Matrix (D × E) B ℂ) (i : I) :
    extract D E i * stack M = M i := by
  ext ⟨d,e⟩ b : 1
  rw [extract_mul]
  rfl

theorem complete : Complete (extract (I := I) D E) := by
  ext ⟨d,e,i⟩ ⟨a,b,j⟩ : 1
  simp [extract,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    ite_and]
  simp only [eq_comm]

omit [DecidableEq B] [Fintype B] in
theorem gram (M : I → Matrix (D × E) B ℂ) : (stack M)ᴴ * stack M = effect M := by
  calc
    _ = (stack M)ᴴ * (∑ i, (extract D E i)ᴴ * extract D E i) * stack M := by
      rw [show (∑ i, (extract D E i)ᴴ * extract D E i) = _ from complete,Matrix.mul_one]
    _ = _ := by
      rw [Matrix.mul_sum,Matrix.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (extract D E i),← conjTranspose_mul,
        extract_stack]

#print axioms complete
#print axioms gram
end Prepare
end Cuts
end Phase.Certification.Integrated
