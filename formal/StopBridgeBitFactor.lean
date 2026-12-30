import StopBridgeBitRound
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
namespace Bits
variable {b d L j : ℕ} {Q : ℝ}

theorem relative {d S T : ℝ} (hd : 0 < d) (ht : 0 ≤ T) (hs : S ≤ T+d) :
    1 + S/d ≤ 2 * (1+T/d) := by
  have hh := div_le_div_of_nonneg_right hs hd.le
  rw [add_div,div_self hd.ne'] at hh
  linarith [div_nonneg ht hd.le]

theorem factor {d S T : ℝ} (hd : 0 < d) (he : 0 < ε) (ht : 0 ≤ T)
    (hs : T ≤ S) (hs' : S ≤ T+d) :
    Resources.cost d T ε ≤ 2 * Resources.cost d S ε := by
  rw [Resources.cost,Resources.cost,mul_max_of_nonneg _ _ (by norm_num)]
  refine max_le_max (le_mul_of_one_le_left (Resources.linear_pos hd he).le (by norm_num)) ?_
  have hS := ht.trans hs
  have hu := relative hd ht hs'
  rw [Resources.quadratic,Resources.quadratic,← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hh := mul_le_mul_of_nonneg_left hu (show 0 ≤ d * ε^2 by positivity)
  linarith only [hh]

theorem within_two (hd : 0 < d) (he : 0 < ε) (hk : cap ≤ d) (L : ℕ) (hQ : 0 ≤ Q) :
    Resources.cost d (spent cap L Q) ε ≤ 2 * Resources.cost d (total cap L Q) ε := by
  have hr := rounded cap L hQ
  exact factor (Nat.cast_pos.mpr hd) he (by unfold spent;positivity) hr.1
    (hr.2.trans (add_le_add le_rfl (Nat.cast_le.mpr hk)))

theorem usable (hd : 0 < d) (hb : 1 < b) (he : 0 < ε) (L : ℕ) (hQ : 0 ≤ Q) :
    let k := levels d b
    k+1 ≤ b ∧ (cuts k L Q : ℝ)*bits (k+1) ≤ Q ∧ cuts k L Q ≤ L-1 ∧
      Resources.cost d (spent k L Q) ε ≤ 2 * Resources.cost d (total k L Q) ε := by
  have hk : 0 < levels d b := by unfold levels;omega
  exact ⟨by unfold levels;omega,affordable hk L hQ,count _ _ hQ,
    within_two hd he (min_le_right _ _) L hQ⟩

#print axioms relative
#print axioms factor
#print axioms within_two
#print axioms usable
end Bits
end Cuts
end Phase.Certification.Integrated
