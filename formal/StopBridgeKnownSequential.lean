import StopBridgeKnownResponse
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


def paths (T : Mat D) (n : ℕ) (C : ∀ H, Test T H → Prop) (P : Mat (D × D) → ℝ) :=
  ∃ (H : Type) (U : Test T H), C H U ∧ U.By n ∧ U.approval (choiOp T) n = 1 ∧
    ∀ J, P J = U.approval J n

theorem path_bounded (hp : Physical A) (C : ∀ H, Test T H → Prop) :
    Bounded A (paths T n C) := by
  rintro P ⟨H,U,_,_,_,hP⟩ J hJ
  rw [hP]
  exact U.range (hp J hJ) n

theorem sequential (ht : Tᴴ * T = 1) (hp : Physical A) (ha : ∃ J, A J)
    (C : ∀ H, Test T H → Prop) :
    sInf {η : ℝ | ∃ (H : Type) (U : Test T H), C H U ∧ U.By n ∧ U.Correct A 1 η} =
      sInf (worst A (paths T n C)) := by
  rw [← equality ha (path_bounded hp C)]
  congr 1
  apply Set.Subset.antisymm
  · rintro η ⟨H,U,hc,hn,h⟩
    obtain ⟨he,hf⟩ := (hn.correct ht hp).mp h
    exact ⟨_,⟨H,U,hc,hn,he,fun _ => rfl⟩,hf⟩
  rintro η ⟨P,⟨H,U,hc,hn,he,hP⟩,hf⟩
  exact ⟨H,U,hc,hn,(hn.correct ht hp).mpr
    ⟨he,fun J hj => (hP J).symm.trans_le (hf J hj)⟩⟩

theorem lifetime_infimum (ht : Tᴴ * T = 1) (hp : Physical A) (ha : ∃ J, A J)
    (l : Limit) (n : ℕ) :
    sInf (misses T A l n) =
      sInf (worst A (paths T n (fun _ U => U.Literal l))) :=
  sequential ht hp ha _

theorem general_infimum (ht : Tᴴ * T = 1) (hp : Physical A) (ha : ∃ J, A J)
    (w : Option ℕ) (n : ℕ) :
    sInf (errors T A n w) =
      sInf (worst A (paths T n (fun _ U => U.Fits w))) :=
  sequential ht hp ha _

#print axioms sequential
#print axioms lifetime_infimum
#print axioms general_infimum
end Minimax
end Known
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
