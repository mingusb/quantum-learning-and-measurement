import ReceiverDesign

/-!
# The largest integer full-strength weight occurs at fifty calls
-/

noncomputable section
namespace QuantumLearning.Receiver

def decay (k : ℕ) : ℝ := (k:ℝ) * (9801/10000:ℝ)^k

theorem decay_up (k : ℕ) (hk : k < 50) : decay k ≤ decay (k+1) := by
  have he : (k:ℝ) ≤ 49 := by exact_mod_cast (show k ≤ 49 by omega)
  rw [decay,decay,pow_succ,Nat.cast_add_one,mul_comm (k:ℝ),mul_comm _ ((9801/10000:ℝ)^k * _),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem decay_down (k : ℕ) (hk : 50 ≤ k) : decay (k+1) ≤ decay k := by
  have he : 50 ≤ (k:ℝ) := by exact_mod_cast hk
  rw [decay,decay,pow_succ,Nat.cast_add_one,mul_comm (k:ℝ),mul_comm _ ((9801/10000:ℝ)^k * _),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem decay_max (k : ℕ) : decay k ≤ decay 50 := by
  rcases le_total k 50 with h|h
  · have hu (m : ℕ) : ∀ p : ℕ, p+m = 50 → decay p ≤ decay 50 := by
      induction m with
      | zero => intro p h; simp at h; exact le_of_eq (congrArg decay h)
      | succ m ih =>
        intro p hp
        exact (decay_up p (by omega)).trans (ih (p+1) (by omega))
    exact hu (50-k) k (by omega)
  · induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (decay_down k hk).trans ih

theorem linear_cost (k : ℕ) :
    (k:ℝ) ≤ 92/5 * (1 + costRatio)^k := by
  have h : decay 50 ≤ 92/5 := by norm_num [decay]
  have he : (9801/10000:ℝ) = (1+costRatio)⁻¹ := by norm_num [costRatio]
  have hh := (decay_max k).trans h
  rw [decay, he, inv_pow, ← div_eq_mul_inv] at hh
  exact (div_le_iff₀ (pow_pos (add_pos zero_lt_one costRatio_pos) k)).mp hh

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.decay_up
#print axioms QuantumLearning.Receiver.decay_down
#print axioms QuantumLearning.Receiver.decay_max
#print axioms QuantumLearning.Receiver.linear_cost

