import StopBridgeKnownPreserve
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

namespace Known
variable {T V W : Mat D} {A B : Mat (D × D) → Prop} {l : Limit} {perfect : Bool}

open Build
variable {w₀ : Option ℕ}


def misses (T : Mat D) (A : Mat (D × D) → Prop) (l : Limit) (n : ℕ) : Set ℝ :=
  {η | ∃ (H : Type) (U : Test T H), U.Literal l ∧ U.By n ∧ U.Correct A 1 η}

def fixed (T : Mat D) (perfect : Bool) (A : Mat (D × D) → Prop) (l : Limit) (η : ℝ) :=
  {c : ℝ | ∃ (H : Type) (U : Test T H) (n : ℕ) (p : ℝ),
    U.Literal l ∧ U.By n ∧ U.Correct A p η ∧ demand perfect p η ∧ (n:ℝ) ≤ c}

def costs (T : Mat D) (perfect : Bool) (A : Mat (D × D) → Prop) (l : Limit) (η : ℝ) :=
  {c : ℝ | ∃ (H : Type) (U : Test T H) (p r : ℝ),
    U.Literal l ∧ U.Correct A p η ∧ demand perfect p η ∧ Tendsto U.cost atTop (𝓝 r) ∧ r ≤ c}

def Test.Fits (U : Test T H) (w : Option ℕ) := ∀ b, w = some b → U.Width b

def budgets (T : Mat D) (perfect : Bool) (A : Mat (D × D) → Prop) (η : ℝ) (w : Option ℕ) :=
  {c : ℝ | ∃ (H : Type) (U : Test T H) (n : ℕ) (p : ℝ),
    U.Fits w ∧ U.By n ∧ U.Correct A p η ∧ demand perfect p η ∧ (n:ℝ) ≤ c}

def errors (T : Mat D) (A : Mat (D × D) → Prop) (n : ℕ) (w : Option ℕ) : Set ℝ :=
  {η | ∃ (H : Type) (U : Test T H), U.Fits w ∧ U.By n ∧ U.Correct A 1 η}

namespace Reduction

variable (h₀ : Reduction T W V A B)
include h₀

theorem fits {U : Test W H} (h : U.Fits w₀) : (h₀.pull U).Fits w₀ :=
  fun _ hb => h₀.width (h _ hb)

theorem miss_le : misses W B l n ⊆ misses T A l n := by
  rintro η ⟨H,U,h,hn,he⟩
  exact ⟨H,h₀.pull U,h₀.literal h,h₀.ends hn,h₀.correct he⟩

theorem fixed_le : fixed W perfect B l η ⊆ fixed T perfect A l η := by
  rintro c ⟨H,U,n,p,h,hn,he,hp,hc⟩
  exact ⟨H,h₀.pull U,n,p,h₀.literal h,h₀.ends hn,h₀.correct he,hp,hc⟩

theorem costs_le : costs W perfect B l η ⊆ costs T perfect A l η := by
  rintro c ⟨H,U,p,r,h,he,hp,ht,hc⟩
  exact ⟨H,h₀.pull U,p,r,h₀.literal h,h₀.correct he,hp,(h₀.cost U) ▸ ht,hc⟩

theorem budgets_le : budgets W perfect B η w₀ ⊆ budgets T perfect A η w₀ := by
  rintro c ⟨H,U,n,p,h,hn,he,hp,hc⟩
  exact ⟨H,h₀.pull U,n,p,h₀.fits h,h₀.ends hn,h₀.correct he,hp,hc⟩

theorem errors_le : errors W B n w₀ ⊆ errors T A n w₀ := by
  rintro η ⟨H,U,h,hn,he⟩
  exact ⟨H,h₀.pull U,h₀.fits h,h₀.ends hn,h₀.correct he⟩

#print axioms miss_le
#print axioms fixed_le
#print axioms costs_le
#print axioms budgets_le
#print axioms errors_le
end Reduction
end Known
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
