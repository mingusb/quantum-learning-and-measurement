import LearnBridgeMomentCount

/-!
# A common upper bound through a prescribed order
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n : ℕ} {T a δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {M : Bath E a} {N : Bath F a} {K : Letters q} {J : Letters p}

def finiteConstant (a T : ℝ) := 2 * (1 + 6 * price a T (2*a*T))

theorem finiteConstant_pos (ha : 0 ≤ a) (hT : 0 ≤ T) : 0 < finiteConstant a T := by
  have h := price_pos ha hT (2*a*T)
  unfold finiteConstant
  positivity

theorem AllTests.mono {ε : ℝ} (h : AllTests T δ M N) (he : δ ≤ ε) : AllTests T ε M N :=
  fun q p h' K J => WindowData.mono (h q p h' K J) he

theorem partialGap_nonneg (T : ℝ) (M : Bath E a) (N : Bath F a) (n : ℕ) :
    0 ≤ partialGap T M N n :=
  sum_nonneg fun _ _ => orderGap_nonneg _ _ _ _

variable [CompleteSpace E] [CompleteSpace F]

theorem partialGap_rate (ha : 0 < a) (hT : 0 < T)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (h : AllTests T δ M N) (n : ℕ) :
    partialGap T M N n ≤ finiteConstant a T ^ n * L δ^2 * δ^(1/(n : ℝ)) := by
  let b := 1 + 6 * price a T (2*a*T)
  have hp := price_pos ha.le hT.le (2*a*T)
  have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have hu (i : ℕ) (hi : i ∈ range n) :
      orderGap T M N (i+1) ≤ b^n * L δ^2 * δ^(1/(n : ℝ)) := by
    have hi' : i+1 ≤ n := mem_range.mp hi
    have ht : ((i+1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi'
    have hre := Real.rpow_le_rpow_of_exponent_ge hδ hδ'
      (one_div_le_one_div_of_le (by positivity) ht)
    have hpow : (6 * price a T (2*a*T))^(i+1) ≤ b^n :=
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) (i+1)).trans
        (pow_le_pow_right₀ hb hi')
    refine (orderGap_rate ha hT (Nat.succ_pos i) hδ.le hδ' h).trans ?_
    have hb' := zero_le_one.trans hb
    gcongr
  refine (sum_le_sum hu).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  have hb' := zero_le_one.trans hb
  refine (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
    (dyads n)) (by positivity)).trans_eq ?_
  change _ = (2*b)^n * L δ^2 * δ^(1/(n : ℝ))
  rw [mul_pow]
  ring

#print axioms partialGap_rate

end QuantumLearning.Control
