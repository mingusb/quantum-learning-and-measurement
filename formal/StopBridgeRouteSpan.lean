import StopBridgeRoutePerCut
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

namespace Bound
variable (l : M.Bound root k)
include l


def span (k n : ℕ) := (n:ℝ) * k

omit l in
theorem span_nonneg (k n : ℕ) : 0 ≤ span k n := by unfold span; positivity

omit l in
theorem span_succ (k n : ℕ) : span k (n+1) = span k n + k := by
  rw [span,span,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

def Depth (M : Loop D H) (root : H) (k : ℕ) (S : ℝ) (R : M.Strategy n) :=
  ∀ h, M.Live root h → Reduced k S (M.clear h) (span k n) (R h)

theorem payable (hl : M.Live root h) (hx : (M.choice h).good x) (hg : M.go h x = true) :
    span k n ≤ span k (n+1) - M.fee h := by
  rw [span_succ,le_sub_iff_add_le]
  exact add_le_add_right (Nat.cast_le.mpr (l.fee _ hl _ hx hg)) _

theorem propagate {R : M.Strategy n} (hr : Depth M root k S R)
    (hs : span k n ≤ S) (hl : M.Live root h) (hx : (M.choice h).good x)
    (hg : M.go h x = true) (y : (M.record h x).X) (hy : (M.record h x).good y) :
    Reduced k S false (span k (n+1)-M.fee h) (R (M.step h x y)) := by
  have hh := hr _ (hl.step hx hg hy)
  by_cases hc : M.clear (M.step h x y) = true
  · rw [hc] at hh
    exact (hh.mono hs).one_level (l.core.clear_next hx hg hy hc)
      ((span_nonneg _ _).trans (l.payable hl hx hg))
  rw [Bool.eq_false_iff.mpr hc] at hh
  exact hh.mono (l.payable hl hx hg)

theorem observes (b : Bool) (hr : Depth M root k S (M.truncated b n))
    (hs : span k n ≤ S) (hl : M.Live root h)
    (hx : (M.choice h).good x) (hg : M.go h x = true) :
    Reduced k S false (span k (n+1)-M.fee h) (M.observe (M.truncated b n) h x) :=
  (l.core.after h x hx hg).keep ((span_nonneg _ _).trans (l.payable hl hx hg))
    (l.measured.after b n h x hx hg) (l.propagate hr hs hl hx hg)

#print axioms payable
#print axioms propagate
#print axioms observes
end Bound
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
