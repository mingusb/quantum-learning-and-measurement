import LearnBridgeBarrierStopped

/-!
# Quadratic barrier increments and the remaining probability allowance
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

def size (B : ℝ) (j : ℕ) := B * ((j:ℝ)+1)^2

def allowance (B : ℝ) (j : ℕ) := 2 / (B * ((j:ℝ)+1))

def step (A B s : ℝ) (j : ℕ) := size B j * (1+A) * exp s

def level (A B : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => level A B j + step A B (level A B j) j

def credit (A : ℝ) (W : I → ℝ) := (A * Fintype.card I + ∑ i, W i) / (1+A)

theorem size_pos (hb : 0 < B) (j : ℕ) : 0 < size B j := by unfold size; positivity

theorem step_pos (ha : 0 ≤ A) (hb : 0 < B) (s : ℝ) (j : ℕ) : 0 < step A B s j := by
  unfold step size
  positivity

theorem level_mono (ha : 0 ≤ A) (hb : 0 < B) : Monotone (level A B) :=
  monotone_nat_of_le_succ fun j => by
    rw [level]
    exact le_add_of_nonneg_right (step_pos ha hb _ j).le

theorem level_nonneg (ha : 0 ≤ A) (hb : 0 < B) (j : ℕ) : 0 ≤ level A B j :=
  level_mono ha hb (Nat.zero_le _)

theorem allowance_nonneg (hb : 0 < B) (j : ℕ) : 0 ≤ allowance B j := by
  unfold allowance
  positivity

theorem summable_cost (hb : 0 < B) (j : ℕ) :
    allowance B (j+1) + 1 / size B j ≤ allowance B j := by
  unfold allowance size
  push_cast
  field_simp
  linarith

theorem credit_nonneg (ha : 0 ≤ A) (hw : ∀ i, 0 ≤ W i) : 0 ≤ credit A W :=
  div_nonneg (add_nonneg (by positivity) (sum_nonneg fun i _ => hw i)) (by positivity)

theorem credit_one (ha : 0 ≤ A) :
    credit A (fun _ : I => 1) = Fintype.card I := by
  rw [credit,sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

theorem credit_average (ha : 0 ≤ A) (hq : full Q) (hw : ∀ i, 0 ≤ W i)
    (R : I → Law X) (s : ℝ) :
    Q.avg (fun x => credit A (fun i => kept (R i) Q (W i) s x)) ≤ credit A W := by
  unfold credit
  simp only [div_eq_mul_inv]
  rw [Law.right,Law.add,Law.const,Law.sum_avg]
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (sum_le_sum fun i _ => preserves hq (hw i) (R i) s)) (by positivity)

#print axioms summable_cost
#print axioms credit_average

end Crossing
end QuantumLearning.Stationary.Info
