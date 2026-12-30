import ResetBridgeNoiseRatios

/-!
# The integer maximizing information per call
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

variable {L n k : ℕ}


def cutoff (v : ℝ) := ⌊1/loss v⌋₊
def period (L : ℕ) (v : ℝ) := if v = 1 then L else min L (cutoff v)
def price (L : ℕ) (v : ℝ) := fullRate (period L v) v

theorem cutoff_positive (hv : Valid v) : 0 < cutoff v := by
  rw [cutoff,Nat.floor_pos,le_div_iff₀ (loss_pos hv),one_mul]
  exact (loss_lt hv).le

theorem cutoff_threshold (hv : Valid v) : m ≤ cutoff v ↔ (m:ℝ)*loss v ≤ 1 := by
  rw [cutoff,← le_div_iff₀ (loss_pos hv)]
  exact Nat.le_floor_iff (by have := loss_pos hv; positivity)

theorem rate_early (hv : Valid v) (h : m ≤ cutoff v) :
    rate m v = fullRate m v :=
  ite_eq_left ((cutoff_threshold hv).mp h)

theorem rate_late (hv : Valid v) (h : cutoff v < m) :
    rate m v = dampedRate m v :=
  ite_eq_right (fun he => (not_le.mpr h) ((cutoff_threshold hv).mpr he))

theorem rising_step (hv : Valid v) (hm : 0 < m) (h : m+1 ≤ cutoff v) :
    rate m v ≤ rate (m+1) v := by
  rw [rate_early hv (by omega : m ≤ cutoff v),rate_early hv h]
  have he := (cutoff_threshold hv).mp h
  rw [Nat.cast_succ] at he
  exact full_rises hm he

theorem falling_step (hv : Valid v) (h : cutoff v ≤ m) :
    rate (m+1) v ≤ rate m v := by
  have hm := (cutoff_positive hv).trans_le h
  rw [rate_late hv (by omega : cutoff v < m+1)]
  rcases h.eq_or_lt with he | he
  · rw [rate_early hv he.ge]
    have hh : 1 ≤ ((m:ℝ)+1)*loss v := by
      rw [← Nat.cast_succ]
      exact (not_le.mp (fun hl => (show ¬ m+1 ≤ cutoff v by omega)
        ((cutoff_threshold hv).mpr hl))).le
    exact crossover hv hm ((cutoff_threshold hv).mp he.ge) hh
  · rw [rate_late hv he]
    exact damped_falls hv hm

theorem below_peak (hv : Valid v) (hn : 0 < n) (hnm : n ≤ m) (hm : m ≤ cutoff v) :
    rate n v ≤ rate m v := by
  induction m,hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih => exact (ih (by omega)).trans (rising_step hv (by omega) hm)

theorem above_peak (hv : Valid v) (hn : cutoff v ≤ n) (hnm : n ≤ m) :
    rate m v ≤ rate n v := by
  induction m,hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih => exact (falling_step hv (hn.trans h)).trans ih

theorem period_eq (hv : Valid v) (L : ℕ) :
    period L v = min L ⌊1/(1-v^2)⌋₊ := ite_eq_right hv.2.ne

theorem rate_peak (hv : Valid v) (hn : 0 < n) (hl : n ≤ L) :
    rate n v ≤ price L v := by
  have he : period L v = min L (cutoff v) := period_eq hv L
  rw [price,he,← rate_early hv (min_le_right _ _)]
  rcases le_total n (cutoff v) with h | h
  · exact below_peak hv hn (le_min hl h) (min_le_right _ _)
  · rw [min_eq_right (h.trans hl)]
    exact above_peak hv le_rfl h

end QuantumLearning.GuardedPhase.Visibility

#print axioms QuantumLearning.GuardedPhase.Visibility.rising_step
#print axioms QuantumLearning.GuardedPhase.Visibility.falling_step
#print axioms QuantumLearning.GuardedPhase.Visibility.rate_peak
