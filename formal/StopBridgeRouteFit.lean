import StopBridgeRouteShape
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

variable {l : Limit} {U : Experiment D H}


theorem spend_repeated (t : ℕ → ℝ) (n k : ℕ) :
    spend t (List.replicate n k) = n * t k := by
  simp [spend,List.sum_replicate,nsmul_eq_mul]

theorem spend_fixed (D : Type) [Fintype D] (n : ℕ) (hk : k ≤ Fintype.card D) :
    spend (level D) (1 :: List.replicate n (k+1)) = (n:ℝ)*k := by
  rw [spend_cons,spend_repeated]
  simp [level,Bits.levels,min_eq_left hk]

theorem spend_log (n k : ℕ) :
    spend Bits.bits (1 :: List.replicate n (k+1)) = Build.bitCost k (n+1) := by
  rw [spend_cons,spend_repeated]
  simp [Bits.bits,Build.bitCost]

omit [DecidableEq D] in
theorem Limit.Valid.permits (hv : l.Valid)
    (hk : 0 < n → 0 < l.size D) (hs : (n:ℝ) * l.size D ≤ l.room D) :
    n + 1 ≤ l.lifetime ∧
    spend (l.charge D) (1 :: List.replicate n (l.size D + 1)) ≤ l.amount := by
  by_cases hn : n = 0
  · subst n
    refine ⟨hv.2.1,?_⟩
    rw [Limit.charge]
    split
    · simpa [Bits.bits,spend] using hv.2.2
    simpa [level,Bits.levels,spend] using hv.2.2
  have hp := hk (Nat.pos_of_ne_zero hn)
  have hh : n ≤ l.lifetime-1 := Nat.cast_le.mp (le_of_mul_le_mul_right
    (hs.trans (l.room_le D)) (by exact_mod_cast hp))
  refine ⟨by omega,?_⟩
  rw [Limit.room] at hs
  rw [Limit.charge]
  split <;> rename_i hlog
  · rw [ite_eq_left hlog] at hs
    rw [spend_log]
    exact Build.total_allows hp (by simpa using hs)
  rw [ite_eq_right hlog] at hs
  rw [spend_fixed _ _ (l.capacity D)]
  exact hs.trans (min_le_left _ _)

omit [DecidableEq D] in
theorem Limit.Valid.fits (hv : l.Valid)
    (hk : 0 < n → 0 < l.size D) (hs : (n:ℝ) * l.size D ≤ l.room D) :
    l.Fits D (1 :: List.replicate n (l.size D + 1)) := by
  obtain ⟨hl,hc⟩ := hv.permits hk hs
  refine ⟨by simpa using hl,?_,hc⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl|hi
  · exact hv.1
  rw [(List.mem_replicate.mp hi).2]
  exact hv.width D

#print axioms spend_fixed
#print axioms spend_log
#print axioms Limit.Valid.fits
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
