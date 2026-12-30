import LearnBridgeBarrierIdentification

/-!
# A successful decoder needs a large terminal log likelihood
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Stationary.Info
namespace Crossing
open ProductTest Samples Real
open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I] {P Q : Law X}
    {A c p q s δ w : ℝ} {j r k N : ℕ}
    {Z O : Type} {S : Menu Z} {f : I → O → ℝ} {K : Z → I → ℝ}

variable {B : ℝ} {W : I → ℝ} {R : I → Law X}

theorem odds {x : Z} {y : I → Z}
    (P : Policy S f r N K) (hf : Decoding f)
    (hp : Positive S) (h : Forward S x y c) (hc : 0 ≤ c) (ha : 0 ≤ A) (hb : 0 < B)
    (hn : N*c ≤ A*Fintype.card I) :
    (∑ i, K (y i) i) ≤ exp (level A B r) + Fintype.card I * (2/B) := by
  have hh := identification (j := 0) (W := fun _ => 1) P hf hp h hc ha hb hn (by simp [level])
  simp only [one_mul,credit_one ha,allowance,Nat.cast_zero,zero_add,mul_one] at hh
  exact hh

theorem crosses {x : Z} {y : I → Z}
    (P : Policy S f r N K) (hf : Decoding f)
    (hp : Positive S) (h : Forward S x y c) (hc : 0 ≤ c) (ha : 0 ≤ A) (hb : 0 < B)
    (hn : N*c ≤ A*Fintype.card I) (hb' : 4 ≤ p*B) (success : ∀ i, p ≤ K (y i) i) :
    Fintype.card I * p / 2 ≤ exp (level A B r) := by
  have hh := (sum_le_sum (s := univ) fun i _ => success i).trans (odds P hf hp h hc ha hb hn)
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  have he : 2/B ≤ p/2 := (div_le_iff₀ hb).mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

#print axioms crosses

end Crossing
end QuantumLearning.Stationary.Info
