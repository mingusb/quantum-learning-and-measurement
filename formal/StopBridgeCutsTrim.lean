import StopBridgeCutsTree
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
variable {L : I → Type} [∀ i, Fintype (L i)]
  {Y' : I → Type} [∀ i, Fintype (Y' i)]
  {R' : ∀ i, Matrix (L i) B ℂ}
variable {F : Flow D B Y} {S' : ℝ} {fresh : Bool} {cap : ℕ}

def hard (cap n : ℕ) (fresh : Bool) : ℝ :=
  (((if fresh then n-1 else n : ℕ) : ℝ) * cap)

theorem hard_nonneg (cap n : ℕ) (fresh : Bool) : 0 ≤ hard cap n fresh := by
  unfold hard
  positivity

omit [DecidableEq B] [DecidableEq D] in
theorem hard_sub (hn : 0 < n) (hk : edge B D fresh ≤ cap) :
    hard cap (n-1) false ≤ hard cap n fresh - edge B D fresh := by
  cases fresh with
  | true => simp [hard,edge]
  | false =>
    have hh : (edge B D false:ℝ) ≤ cap := by exact_mod_cast hk
    simp only [hard,Bool.false_eq_true,ite_false,Nat.cast_sub hn,Nat.cast_one]
    linarith

omit [DecidableEq B] [DecidableEq D] in
theorem minimum_sub (S : ℝ) (hn : 0 < n) (hk : edge B D fresh ≤ cap) :
    min (S - edge B D fresh) (hard cap (n-1) false) ≤
      min S (hard cap n fresh) - edge B D fresh := by
  rw [le_sub_iff_add_le]
  refine le_min ?_ ?_
  · rw [← le_sub_iff_add_le]
    exact min_le_left _ _
  · rw [← le_sub_iff_add_le]
    exact (min_le_right _ _).trans (hard_sub hn hk)

namespace Tree

theorem trim (h : Tree D cap fresh S F) (hn : ∀ y, F.length y ≤ n) :
    Tree D cap fresh (min S (hard cap n fresh)) F := by
  induction h generalizing n with
  | read hs hm => exact .read (le_min hs (hard_nonneg _ _ _)) hm
  | branch hs hr _ ih =>
    exact .branch (le_min hs (hard_nonneg _ _ _)) hr (fun i => ih i (fun y => hn ⟨i,y⟩))
  | call hn' hc hk hw _ ih =>
    obtain ⟨y⟩ := hn'
    simp only [Flow.next] at hn
    have h0 : 0 < n := by have := hn y;omega
    exact .call ⟨y⟩ hc hk hw
      ((ih (n:=n-1) (fun y => by have := hn y;omega)).mono (minimum_sub _ h0 hk))

theorem budget (h : Tree D cap true S F) (hn : ∀ y, F.length y ≤ n) :
    Tree D cap true (min S (((n-1:ℕ):ℝ) * cap)) F := h.trim hn

#print axioms trim
#print axioms budget
end Tree
end Cuts
end Phase.Certification.Integrated
