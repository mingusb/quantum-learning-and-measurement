import ResetBridgeNoiseRepeat

/-!
# Finite budgets, exact multiples and the cost of unused calls
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

variable {L n k : ℕ}


theorem Visible.bellman_upper (hv : Visible v) (hl : 0 < L) (m : ℕ) :
    bellman v L m ≤ (m:ℝ) * price L v := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [bellman_zero]
    obtain ⟨n,hn,hL,hM,he⟩ := bellman_choice v hl hm
    have h := ih (m-n) (Nat.sub_lt hm hn)
    rw [Nat.cast_sub hM] at h
    rw [he]
    linarith only [hv.deadline_le hL,h]

theorem Visible.divisible (hv : Visible v) (hl : 0 < L) (h : period L v ∣ m) :
    bellman v L m = (m:ℝ) * price L v := by
  apply le_antisymm (hv.bellman_upper hl m)
  obtain ⟨r,hr⟩ := h
  obtain ⟨_,_,_,_,_,_,hp,he⟩ := hv.repeated hl r
  rw [hr,Nat.mul_comm,Nat.cast_mul,← he]
  exact hp.policy.upper hv

theorem Visible.monotone (hv : Visible v) (hl : 0 < L) :
    Monotone (bellman v L) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := bellman_step v Nat.one_pos hl (Nat.succ_pos n)
  rw [Nat.succ_sub_one] at h
  exact (le_add_of_nonneg_left (hv.nonnegative 1)).trans h

theorem Visible.blocks (hv : Visible v) (hl : 0 < L) (m : ℕ) :
    ((m/period L v : ℕ):ℝ) * period L v * price L v ≤ bellman v L m := by
  have h := hv.monotone hl (Nat.div_mul_le_self m (period L v))
  rw [hv.divisible hl (dvd_mul_left _ _),Nat.cast_mul] at h
  exact h

theorem Visible.error (hv : Visible v) (hl : 0 < L) (m : ℕ) :
    0 ≤ (m:ℝ)*price L v - bellman v L m ∧
    (m:ℝ)*price L v - bellman v L m ≤ (period L v : ℝ)*price L v := by
  refine ⟨sub_nonneg.mpr (hv.bellman_upper hl m),?_⟩
  have h : m ≤ period L v + m / period L v * period L v := by
    rw [Nat.mul_comm]
    exact (Nat.mod_add_div m (period L v)).symm.trans_le
      (Nat.add_le_add_right (Nat.mod_lt _ (hv.period_positive hl)).le _)
  have h' : (m:ℝ) ≤ (period L v:ℝ) + (m / period L v : ℕ) * (period L v:ℝ) := by
    exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_right h' (price_nonneg L v),hv.blocks hl m]

end QuantumLearning.GuardedPhase.Visibility

#print axioms QuantumLearning.GuardedPhase.Visibility.Visible.divisible
#print axioms QuantumLearning.GuardedPhase.Visibility.Visible.error
