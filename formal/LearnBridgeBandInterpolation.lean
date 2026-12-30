import LearnBridgeRestrictedBessel

/-!
# Finite sequence interpolation for local Fourier tests at any integer exponent
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b c : ℝ} {I J : Set ℝ} {f g : ℝ → E}

open Bessel
namespace Dual

variable {p : ℕ} {d u r : ℝ} {q : ℤ → ℂ}

def Price (p : ℕ) (d : ℝ) (q : ℤ → ℂ) :=
  ∀ s : Finset ℤ, ∑ i ∈ s, ‖q i‖^p ≤ d^p

theorem cutoff (p : ℕ) (hp : 1 ≤ p) (hd : 0 < d) (hu : 0 < u)
    (x : ℝ) (hx : 0 ≤ x) :
    x ≤ d*u + x^p / (d*u)^(p-1) := by
  rcases le_total x (d*u) with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  refine (le_div_iff₀ (by positivity : 0 < (d*u)^(p-1))).mpr ?_ |>.trans
    (le_add_of_nonneg_left (by positivity))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) hx).trans_eq ?_
  rw [← pow_succ',Nat.sub_add_cancel hp]

theorem weighted_cutoff (hp : 1 ≤ p) (hd : 0 < d) (hu : 0 < u) (hq : Price p d q)
    (s : Finset ℤ) {w : ℤ → ℝ} {b : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hb : ∀ i, w i ≤ u^p * (u^p * b)) :
    ∑ i ∈ s, ‖q i‖ * w i ≤ d*u * (∑ i ∈ s, w i) + d*u * (u^p * b) := by
  have hb' : 0 ≤ u^p * (u^p * b) := (hw 0).trans (hb 0)
  calc
    _ ≤ ∑ i ∈ s, (d*u*w i + (‖q i‖^p / (d*u)^(p-1)) * (u^p * (u^p * b))) := by
      refine sum_le_sum fun i _ => ?_
      refine (mul_le_mul_of_nonneg_right (cutoff p hp hd hu _ (norm_nonneg _)) (hw i)).trans ?_
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb i) (by positivity))
    _ ≤ d*u * (∑ i ∈ s, w i) + d^p / (d*u)^(p-1) * (u^p * (u^p * b)) := by
      rw [sum_add_distrib,← mul_sum,← sum_mul,← sum_div]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hq s) (by positivity)) hb')
    _ = _ := by
      congr 1
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
      simp only [Nat.succ_sub_one,pow_succ,mul_pow]
      field_simp

#print axioms cutoff
#print axioms weighted_cutoff

end Dual
end QuantumLearning.Stationary
