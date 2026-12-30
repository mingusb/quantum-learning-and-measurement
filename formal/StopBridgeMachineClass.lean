import StopBridgeMachinePhysical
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

namespace Loop.Campaign
open Engine
variable {U : Campaign D H cap S}

open Build
variable {b k L : ℕ} {Q : ℝ} {perfect : Bool} {M : Set ℝ}


theorem Hard.correct_iff (h : U.Hard n) (ha : Physical A') :
    U.Correct A' p η ↔ U.approval (choiOp 1) n = p ∧ ∀ J, A' J → U.approval J n ≤ η := by
  constructor
  · rintro ⟨hp,hh⟩
    refine ⟨tendsto_nhds_unique (h.approval (unitary_channel _ (by simp))) hp,fun J hj => ?_⟩
    obtain ⟨q,hq,hq'⟩ := hh J hj
    have he := tendsto_nhds_unique (h.rejected (ha J hj)) hq'
    linarith only [hq,he]
  rintro ⟨hp,hh⟩
  exact ⟨hp ▸ h.approval (unitary_channel _ (by simp)),
    fun J hj => ⟨_,sub_le_sub_left (hh J hj) _,h.rejected (ha J hj)⟩⟩

def misses (A : Mat (D × D) → Prop) (cap n : ℕ) (S : ℝ) : Set ℝ :=
  {η | ∃ (H : Type) (U : Campaign D H cap S), U.Hard n ∧ U.Correct A 1 η}

theorem Hard.runs (h : U.Hard n) :
    Runs cap S n (fun J => U.approval J n) (fun J => (U.stream.book J n true).2) :=
  ⟨H,U,h,fun _ _ => rfl⟩

theorem misses_eq [Nonempty D] (ha : Physical A') (cap n : ℕ) (S : ℝ) :
    misses A' cap n S = Risk.misses A' cap n S := by
  rw [← achieved_eq ha]
  ext η
  constructor
  · rintro ⟨H,U,h,hh⟩
    exact ⟨_,_,executed h.runs.realized,(h.correct_iff ha).mp hh⟩
  rintro ⟨P,C,hp,ht,he⟩
  obtain ⟨H,U,h,hh⟩ := runs_iff.mpr (executed_iff.mp hp)
  refine ⟨H,U,h,(h.correct_iff ha).mpr ⟨?_,fun J hj => ?_⟩⟩
  · exact (congrArg Prod.fst (hh _ (unitary_channel _ (by simp)))).trans ht
  exact (congrArg Prod.fst (hh J (ha J hj))).trans_le (he J hj)

#print axioms Hard.correct_iff
#print axioms Hard.runs
#print axioms misses_eq
end Loop.Campaign
end Sequential
end Cuts
end Phase.Certification.Integrated
