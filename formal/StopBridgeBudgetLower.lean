import StopBridgeLifetimeLower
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
variable {A' : Mat (D × D) → Prop} {p : ℝ}
variable {H : Stops D} {P Q : Mat (D × D) → ℝ}

namespace Risk

def trimmed (S : ℝ) (n cap : ℕ) := min S (((n-1:ℕ):ℝ)*cap)

theorem arbitrary (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hS : 0 ≤ S) (cap n : ℕ) :
    -log (optimum (ChannelFault D ε) cap n S) ≤ 5400 * exp 1 *
      min (n*ε/dim D) (n*ε^2/dim D * (1+trimmed S n cap/dim D)) :=
  (bound (Standard.channels hd he he') cap n hS).2

theorem unitary (ho : ordinary D ε) (hS : 0 ≤ S) (cap n : ℕ) :
    -log (optimum (UnitFault D ε) cap n S) ≤ 5400 * exp 1 *
      min (n*ε/dim D) (n*ε^2/dim D * (1+trimmed S n cap/dim D)) :=
  (bound (Standard.gates ho) cap n hS).2

theorem exceptional (hd : Fintype.card D = 2) (he : 1/2 < ε) (he' : ε < 1)
    (hS : 0 ≤ S) (cap n : ℕ) :
    -log (optimum (UnitFault D ε) cap n S) ≤ 60 * log (1/(1-ε^2)) * n :=
  (special unit_includes hd.ge he he' cap n hS).2

theorem among {M : Set ℝ} (hm : M.Nonempty)
    (h : ∀ η ∈ M, η ∈ misses A' cap n S) (hl : 0 < optimum A' cap n S) :
    0 < sInf M ∧ -log (sInf M) ≤ -log (optimum A' cap n S) := by
  have hb : BddBelow (misses A' cap n S) := by
    by_contra hn
    have hh : optimum A' cap n S = 0 := Real.sInf_of_not_bddBelow hn
    linarith
  have he : optimum A' cap n S ≤ sInf M := le_csInf hm fun η hη => csInf_le hb (h η hη)
  exact ⟨hl.trans_le he,neg_le_neg (log_le_log hl he)⟩

theorem realized {M : Set ℝ} (hm : M.Nonempty) (ha : Physical A')
    (h : ∀ η ∈ M, ∃ P Q : Mat (D × D) → ℝ, Realized cap S n P Q ∧
      P (choiOp 1) = 1 ∧ ∀ J, A' J → P J ≤ η)
    (hs : Standard A' ε) (hS : 0 ≤ S) :
    0 < sInf M ∧ -log (sInf M) ≤
      Resources.constant * Resources.score (dim D) (trimmed S n cap) ε n := by
  have hm' : ∀ η ∈ M, η ∈ misses A' cap n S := by
    intro η hη
    obtain ⟨_,_,hp,ht,hc⟩ := h η hη
    exact hp.risk ha ht hc
  obtain ⟨hp,hb⟩ := bound hs cap n hS
  obtain ⟨ht,hh⟩ := among hm hm' hp
  exact ⟨ht,hh.trans hb⟩

#print axioms arbitrary
#print axioms unitary
#print axioms exceptional
#print axioms realized
end Risk
end Cuts
end Phase.Certification.Integrated
