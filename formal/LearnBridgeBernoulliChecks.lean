import LearnBridgeRepeatedLaw

/-!
# Simultaneous approximation of all listed Bernoulli probabilities
-/

open Finset
noncomputable section
namespace QuantumLearning.Calibration

open ProductTest

variable {X : Type*} [Fintype X] {n m : ℕ} {P : Law X} {f : X → ℝ}
variable {p : ℝ} {γ : ℝ}

def coin (p : Set.Icc (0:ℝ) 1) : Law Bool where
  p y := if y then p.val else 1-p.val
  pos y := by cases y; exact sub_nonneg.mpr p.property.2; exact p.property.1
  total := by simp

def digit (x : Bool) : ℝ := if x then 1 else 0

def frequency (w : Fin n → Bool) := total digit w / n

theorem coin_mean (p : Set.Icc (0:ℝ) 1) :
    (coin p).avg (fun y => digit y - p.val) = 0 := by
  simp [Law.avg, coin, digit]
  ring

theorem coin_variance (p : Set.Icc (0:ℝ) 1) :
    (coin p).avg (fun y => (digit y - p.val)^2) ≤ 1 := by
  apply Law.upper
  intro y
  have hp := p.property
  cases y <;> simp [digit] <;> rw [abs_le] <;> constructor <;> linarith [hp.1,hp.2]

theorem frequency_error (p : Set.Icc (0:ℝ) 1) (hn : 0 < n) :
    (iid (coin p) n).avg (fun w => (frequency w - p.val)^2) ≤ 1/n := by
  have hh : (0:ℝ) < n := by positivity
  have he (w : Fin n → Bool) :
      (frequency w - p.val)^2 = (total (fun y => digit y - p.val) w)^2 * (n:ℝ)⁻¹^2 := by
    simp only [frequency, total, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp_rw [he, Law.right]
  exact (mul_le_mul_of_nonneg_right (total_square (coin_mean p) (coin_variance p) n)
    (sq_nonneg _)).trans_eq (by field_simp)

abbrev Data (m n : ℕ) := Fin m → Fin n → Bool

def sample (p : Fin m → Set.Icc (0:ℝ) 1) (n : ℕ) : Law (Data m n) :=
  cube (fun i => iid (coin (p i)) n)

def error (p : Fin m → Set.Icc (0:ℝ) 1) (w : Data m n) :=
  ∑ i, (frequency (w i) - (p i).val)^2

theorem error_bound (p : Fin m → Set.Icc (0:ℝ) 1) (hn : 0 < n) :
    (sample p n).avg (error p) ≤ (m:ℝ)/n := by
  unfold sample error
  rw [Law.sum_avg]
  calc
    _ ≤ ∑ _ : Fin m, (1:ℝ)/n := by
      refine sum_le_sum fun i _ => ?_
      rw [marginal _ i (fun w => (frequency w - (p i).val)^2)]
      exact frequency_error _ hn
    _ = _ := by simp [div_eq_mul_inv]

#print axioms frequency_error
#print axioms error_bound

end QuantumLearning.Calibration
