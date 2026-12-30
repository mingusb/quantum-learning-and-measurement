import StopBridgeRouteUniversal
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

namespace Experiment
open Build
variable {U : Experiment D H} {perfect : Bool} {R₀ : ℝ≥0∞}

variable {l : Limit} {M : Set ℝ}

open Phase.Certification.Finite
open Engine.Machine


abbrev Family (D : Type) [Fintype D] [DecidableEq D] := ∀ H : Type, Experiment D H → Prop

def all (D : Type) [Fintype D] [DecidableEq D] : Family D := fun _ _ => True

def registers (D : Type) [Fintype D] [DecidableEq D] (b : ℕ) : Family D :=
  fun _ U => U.Width b

def budgets (perfect : Bool) (A : Mat (D × D) → Prop) (η : ℝ) (P : Family D) :=
  {c : ℝ | ∃ (H : Type) (U : Experiment D H) (n : ℕ) (p : ℝ),
    P H U ∧ U.Hard n ∧ U.Correct A p η ∧ demand perfect p η ∧ (n:ℝ) ≤ c}

variable {P : Family D}

theorem offers : fixed perfect A' l η ⊆ budgets perfect A' η (registers D l.width) := by
  rintro c ⟨H,U,n,p,h,hn,ha,hp,hc⟩
  exact ⟨H,U,n,p,h.width,hn,ha,hp,hc⟩

theorem relax : budgets perfect A' η P ⊆ budgets perfect A' η (all D) := by
  rintro c ⟨H,U,n,p,_,hn,ha,hp,hc⟩
  exact ⟨H,U,n,p,trivial,hn,ha,hp,hc⟩

theorem joint [Nonempty D] (U : Experiment D H) (n : ℕ) :
    Build.Product.certified n (fun J => U.approval J n) :=
  Build.Product.realized (realized U.any n)

theorem subset_joint [Nonempty D] (ha : Physical A') :
    budgets perfect A' η P ⊆ Build.Product.budgets perfect A' η := by
  rintro c ⟨H,U,n,p,_,hn,hu,hp,hc⟩
  obtain ⟨ht,hh⟩ := hn.correct ha hu
  obtain ⟨F,hF,he⟩ := U.joint n
  have h₀ : law F 1 true = p := (he _ (unitary_channel _ (by simp))).trans ht
  exact ⟨n,F,hF,h₀ ▸ hp,fun J hj => (he _ (ha J hj)).trans_le (hh J hj),hc⟩

#print axioms offers
#print axioms joint
#print axioms subset_joint
end Experiment
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
