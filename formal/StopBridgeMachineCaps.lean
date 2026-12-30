import StopBridgeMachineRates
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


def allowance (D : Type) [Fintype D] (b L : ℕ) (A : ℝ) :=
  min A (((L-1:ℕ):ℝ)*capacity D b)

def Order (perfect : Bool) (A : Mat (D × D) → Prop) (b L : ℕ) (R ε η : ℝ) :=
  let k := capacity D b
  let S := allowance D b L R
  let v := Resources.cost (dim D) S ε * log (1/η)
  costBand v (fixed perfect A k S η) ∧ costBand v (costs perfect A k S η) ∧
    ∀ n, 0 < n → Build.band (Build.scale D n k S ε) (misses A k n S)

theorem size_lifetime (hs : Standard A' ε) (ha : ∀ J, A' J → ChannelFault D ε J)
    (hl : 0 < L) (hR : 0 ≤ R) (hr : allowed perfect η) (b : ℕ) :
    Order perfect A' b L R ε η := by
  have hk : capacity D b ≤ Fintype.card D := min_le_right _ _
  have hS : 0 ≤ allowance D b L R := le_min hR (by positivity)
  have hL : allowance D b L R ≤ ((L-1:ℕ):ℝ)*capacity D b := min_le_right _ _
  have ht := both hs ha hl hk hS hL hr
  exact ⟨ht.1,ht.2,fun _ hn => every hs ha hn hl hk hS hL⟩

theorem channels (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hl : 0 < L) (hR : 0 ≤ R) (hr : allowed perfect η) (b : ℕ) :
    Order perfect (ChannelFault D ε) b L R ε η :=
  size_lifetime (Standard.channels hd he he') (fun _ h => h) hl hR hr b

theorem gates (ho : ordinary D ε)
    (hl : 0 < L) (hR : 0 ≤ R) (hr : allowed perfect η) (b : ℕ) :
    Order perfect (UnitFault D ε) b L R ε η :=
  size_lifetime (Standard.gates ho) Build.unit_fault hl hR hr b

#print axioms size_lifetime
#print axioms channels
#print axioms gates
end Loop.Campaign
end Sequential
end Cuts
end Phase.Certification.Integrated
