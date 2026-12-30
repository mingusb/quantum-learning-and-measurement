import ResetBridgeNoisePeak

/-!
# The optimal reset period with an imposed lifetime cap
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

variable {L n k : ℕ}


theorem period_zero (L : ℕ) : period L 0 = min L 1 := by
  simp [period,cutoff,loss]

theorem period_one (L : ℕ) : period L 1 = L := by simp [period]

theorem period_le (L : ℕ) (v : ℝ) : period L v ≤ L := by
  unfold period
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem Visible.period_positive (hv : Visible v) (hl : 0 < L) : 0 < period L v := by
  rcases hv.1.eq_or_lt with h | h
  · subst v
    rw [period_zero]
    exact lt_min hl Nat.one_pos
  rcases hv.2.eq_or_lt with he | he
  · subst v
    rwa [period_one]
  rw [period_eq ⟨h,he⟩]
  exact lt_min hl (cutoff_positive ⟨h,he⟩)

theorem Visible.short (hv : Visible v) (L : ℕ) : (period L v:ℝ) * loss v ≤ 1 := by
  rcases hv.1.eq_or_lt with h | h
  · subst v
    simp [period_zero,loss]
  rcases hv.2.eq_or_lt with he | he
  · subst v
    simp [loss]
  have hu : Valid v := ⟨h,he⟩
  exact (cutoff_threshold hu).mp ((period_eq hu L).trans_le (min_le_right _ _))

theorem price_nonneg (L : ℕ) (v : ℝ) : 0 ≤ price L v := full_nonnegative _ _

theorem price_eq (L : ℕ) (v : ℝ) :
    price L v = v^2 * period L v * (1-(1-v^2))^(period L v-1) := by
  rw [price,fullRate,loss,mul_comm _ (v^2)]

theorem Visible.best_rate (hv : Visible v) (hn : 0 < n) (hl : n ≤ L) :
    rate n v ≤ price L v := by
  rcases hv.1.eq_or_lt with h | h
  · subst v
    simp [rate,fullRate,dampedRate,price]
  rcases hv.2.eq_or_lt with he | he
  · subst v
    simpa [price,period_one,rate,fullRate,loss] using hl
  exact rate_peak ⟨h,he⟩ hn hl

theorem Visible.peak (hv : Visible v) (hl : 0 < L) :
    IsGreatest ((fun n => rate n v) '' Set.Icc 1 L) (price L v) := by
  constructor
  · refine ⟨_,⟨hv.period_positive hl,period_le L v⟩,?_⟩
    change rate (period L v) v = price L v
    rw [rate,ite_eq_left (hv.short L),price]
  · rintro _ ⟨_,⟨hn,hL⟩,rfl⟩
    exact hv.best_rate hn hL

theorem Visible.deadline_le (hv : Visible v) (hl : m ≤ L) :
    I m v ≤ (m:ℝ)*price L v := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [idle]
  exact mul_le_mul_of_nonneg_left (hv.best_rate hm hl) (by positivity)

end QuantumLearning.GuardedPhase.Visibility

#print axioms QuantumLearning.GuardedPhase.Visibility.Visible.peak
#print axioms QuantumLearning.GuardedPhase.Visibility.Visible.deadline_le
