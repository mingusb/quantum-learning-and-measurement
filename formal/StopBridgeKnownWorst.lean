import StopBridgeKnownCounter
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

variable {M : Set ℝ}

variable {U : Test T H} {R₀ : ℝ≥0∞}

namespace Minimax

variable {R : (Mat (D × D) → ℝ) → Prop} {P : Mat (D × D) → ℝ}


def actual (A : Mat (D × D) → Prop) (P : Mat (D × D) → ℝ) :=
  sSup (P '' {J | A J})

def worst (A : Mat (D × D) → Prop) (R : (Mat (D × D) → ℝ) → Prop) :=
  {r : ℝ | ∃ P, R P ∧ actual A P = r}

def feasible (A : Mat (D × D) → Prop) (R : (Mat (D × D) → ℝ) → Prop) :=
  {r : ℝ | ∃ P, R P ∧ ∀ J, A J → P J ≤ r}

def Bounded (A : Mat (D × D) → Prop) (R : (Mat (D × D) → ℝ) → Prop) :=
  ∀ P, R P → ∀ J, A J → P J ∈ Set.Icc (0:ℝ) 1

omit [Fintype D] [DecidableEq D]
theorem dominates (h : Bounded A R) (hp : R P) (hJ : A J) : P J ≤ actual A P := by
  apply le_csSup _ (Set.mem_image_of_mem P hJ)
  refine ⟨1,?_⟩
  rintro _ ⟨K,hK,rfl⟩
  exact (h _ hp K hK).2

theorem included (h : Bounded A R) : worst A R ⊆ feasible A R := by
  rintro _ ⟨P,hp,rfl⟩
  exact ⟨P,hp,fun _ hj => dominates h hp hj⟩

theorem cofinal (ha : ∃ J, A J) (h : c ∈ feasible A R) :
    ∃ r ∈ worst A R, r ≤ c := by
  obtain ⟨J,hJ⟩ := ha
  obtain ⟨P,hp,hf⟩ := h
  refine ⟨_,⟨P,hp,rfl⟩,csSup_le ⟨_,Set.mem_image_of_mem P hJ⟩ ?_⟩
  rintro _ ⟨K,hK,rfl⟩
  exact hf K hK

theorem lower (ha : ∃ J, A J) (h : Bounded A R) : BddBelow (feasible A R) := by
  obtain ⟨J,hJ⟩ := ha
  refine ⟨0,?_⟩
  rintro _ ⟨P,hp,hf⟩
  exact (h P hp J hJ).1.trans (hf J hJ)

theorem equality (ha : ∃ J, A J) (h : Bounded A R) :
    sInf (feasible A R) = sInf (worst A R) := by
  by_cases he : (feasible A R).Nonempty
  · obtain ⟨_,hc⟩ := he
    obtain ⟨r,hr,_⟩ := cofinal ha hc
    have hl := lower ha h
    refine le_antisymm (csInf_le_csInf hl ⟨r,hr⟩ (included h)) (le_csInf ⟨_,hc⟩ ?_)
    intro c h₀
    obtain ⟨r,hr,hu⟩ := cofinal ha h₀
    exact (csInf_le (hl.mono (included h)) hr).trans hu
  have hh : ¬(worst A R).Nonempty := fun hw => he (hw.mono (included h))
  rw [Set.not_nonempty_iff_eq_empty.mp he,Set.not_nonempty_iff_eq_empty.mp hh]

#print axioms cofinal
#print axioms equality
end Minimax
end Known
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
