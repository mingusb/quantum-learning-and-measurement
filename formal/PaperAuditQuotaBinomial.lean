import PaperAuditQuotaSpread

/-!
# Moments of the binomial error count
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Quota

open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

def mass (n : ℕ) (a : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * a^k * (1-a)^(n-k)

theorem mass_nonneg {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (n k : ℕ) :
    0 ≤ mass n a k := by
  have hu := sub_nonneg.mpr ha.2
  have hl := ha.1
  unfold mass
  positivity

theorem mass_total (n : ℕ) (a : ℝ) : ∑ k ∈ range (n+1), mass n a k = 1 := by
  have h := add_pow a (1-a) n
  rw [show a + (1-a) = 1 by ring, one_pow] at h
  refine Eq.trans (sum_congr rfl ?_) h.symm
  intro i _
  unfold mass
  ring

lemma mass_lower (n k : ℕ) (a : ℝ) :
    mass (n+1) a (k+1) * (↑(k+1 : ℕ) : ℝ) = (↑(n+1 : ℕ) : ℝ) * a * mass n a k := by
  have h : (↑(n+1 : ℕ) : ℝ) * n.choose k =
      (↑((n+1).choose (k+1)) : ℝ) * (↑(k+1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  unfold mass
  rw [Nat.add_sub_add_right, pow_succ a k]
  linear_combination -a^(k+1) * (1-a)^(n-k) * h

theorem mass_mean (n : ℕ) (a : ℝ) :
    ∑ k ∈ range (n+1), mass n a k * (k:ℝ) = (n:ℝ)*a := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    simp only [mass_lower, Nat.cast_zero, mul_zero, add_zero, ← mul_sum, mass_total, mul_one]

theorem mass_variance (n : ℕ) (a : ℝ) :
    variance (mass n a) (n+1) = n*a*(1-a) := by
  unfold variance
  rw [mass_mean]
  cases n with
  | zero => simp
  | succ n =>
    have h (k : ℕ) :
        mass (n+1) a (k+1) * (↑(k+1 : ℕ) : ℝ)^2 =
        (↑(n+1 : ℕ) : ℝ)*a * (mass n a k * (k:ℝ) + mass n a k) := by
      rw [sq, ← mul_assoc, mass_lower]
      push_cast
      ring
    rw [sum_range_succ']
    simp only [h, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero, ← mul_sum, sum_add_distrib, mass_mean, mass_total]
    push_cast
    ring

#print axioms mass_nonneg
#print axioms mass_total
#print axioms mass_lower
#print axioms mass_mean
#print axioms mass_variance
end QuantumLearning.PaperAudit.Quota
