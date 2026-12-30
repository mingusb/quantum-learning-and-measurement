import StopBridgeKnownJoint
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

variable {F : Y → Mat (Slots n D)} {F₀ : Bool → Mat (Slots n D)}


theorem noise_risk (ht : Tᴴ * T = 1) (ε : ℝ) (n : ℕ) :
    risk T (noise T ε) n = Noise.misses D n ε := by
  rw [(noise_pair ht ε).risk_eq]
  refine Set.Subset.antisymm ?_ ?_
  · rintro η ⟨F,hF,hf,hj⟩
    exact ⟨F,hF,hf,fun J hJ hε => hj J ⟨hJ,hε⟩⟩
  rintro η ⟨F,hF,hf,hj⟩
  exact ⟨F,hF,hf,fun J hJ => hj J hJ.1 hJ.2⟩

theorem gates_risk (ht : Tᴴ * T = 1) (ε : ℝ) (n : ℕ) :
    risk T (gates T ε) n = Short.misses D n ε := by
  rw [(gates_pair ht ε).risk_eq]
  refine Set.Subset.antisymm ?_ ?_
  · rintro η ⟨F,hF,hf,hj⟩
    exact ⟨F,hF,hf,fun V hV => hj (choiOp V) ⟨V,hV,rfl⟩⟩
  rintro η ⟨F,hF,hf,hj⟩
  refine ⟨F,hF,hf,?_⟩
  rintro _ ⟨V,hV,rfl⟩
  exact hj V hV

#print axioms noise_risk
#print axioms gates_risk
end Known
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
