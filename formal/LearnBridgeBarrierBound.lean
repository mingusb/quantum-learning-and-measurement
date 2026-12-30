import LearnBridgeBarrierHit
import LearnBridgeBarrierLift

/-!
# Iterating clipped logarithms with the stated confidence correction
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

theorem clip (ha : 0 ≤ A) (hb : 0 < B) (hp : 1/2 ≤ p) (hu : p ≤ 1)
    {x : ℝ} (hx : 0 < x) (h : x*p/2 ≤ exp (level A B r)) :
    depth 1 x ≤ raised A B p r := by
  have hp' : 0 < p := by linarith
  have ht := factor_one ha hb hp' hu r
  refine max_le (raised_one ha hb hp' hu r) ?_
  have he : x ≤ exp (level A B r) * 4 := by nlinarith
  have hh := log_le_log hx he
  rw [log_mul (exp_pos _).ne' (by norm_num),log_exp] at hh
  exact hh.trans (add_le_add le_rfl (log_le_log (by norm_num)
    (show 4 ≤ 64 * factor A B p r by linarith)))

theorem invert (ha : 0 ≤ A) (hb : 0 < B) (hp : 0 < p) (hu : p ≤ 1)
    {x : ℝ} (hx : 1 ≤ x) (j k : ℕ)
    (h : x ≤ raised A B p (j+k)) : depth k x ≤ raised A B p j := by
  induction k generalizing j with
  | zero => exact h
  | succ k ih =>
    have h₁ := ih (j+1) (by rwa [show j+1+k=j+(k+1) by omega])
    rw [depth]
    refine max_le (raised_one ha hb hp hu j) ?_
    exact (log_le_iff_le_exp (zero_lt_one.trans_le (depth_one _ hx))).mpr
      (h₁.trans (lifted ha hb hp hu j))

theorem lower {x : Z} {y : I → Z} [Nonempty I]
    (P : Policy S f (r+1) N K) (hf : Decoding f)
    (hp : Positive S) (h : Forward S x y c) (hc : 0 ≤ c) (ha : 0 ≤ A)
    (hn : N*c ≤ A*Fintype.card I) (hp' : p ∈ Set.Icc (1/2:ℝ) 1)
    (success : ∀ i, p ≤ K (y i) i) :
    depth (r+1) (Fintype.card I) ≤ 46*(1+A) := by
  have hj : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  have hb : (0:ℝ) < 8 := by norm_num
  have ht := crosses P hf hp h hc ha hb hn (by linarith [hp'.1]) success
  have hl := clip ha hb hp'.1 hp'.2 (zero_lt_one.trans_le hj) ht
  rw [Nat.add_comm r 1] at hl ⊢
  rw [depth_add]
  exact (invert ha hb (by linarith [hp'.1]) hp'.2 (depth_one 1 hj) 1 r hl).trans
    (raised_initial ha hp'.1)

#print axioms invert
#print axioms lower

end Crossing
end QuantumLearning.Stationary.Info
