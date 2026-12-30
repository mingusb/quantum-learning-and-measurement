import LearnBridgeBudget

/-!
# Rounding a fixed-input calibration plan

The number of preparations is a multiple of the chosen block length.
The confidence parameter is the only argument in the rate constant.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

def length (d R : ℕ) := min R (d^2)

def target (d R : ℕ) (ε : ℝ) :=
  max ((d:ℝ)^2) ((d:ℝ)^3 / Real.sqrt R) / ε^2

def count (d R : ℕ) (ε η : ℝ) :=
  ⌈budget d (length d R) (ε/16) (confidence η)⌉₊

def constant (η : ℝ) := 16384 * (confidence η + 8) + 1

variable {d R : ℕ} {ε η : ℝ}

theorem length_pos (hd : 0 < d) (hr : 0 < R) : 0 < length d R :=
  lt_min hr (by positivity)

theorem length_budget (d R : ℕ) (ε η : ℝ) :
    budget d (length d R) (ε/16) (confidence η) ≤ count d R ε η := Nat.le_ceil _

theorem count_pos (hd : 0 < d) (hr : 0 < R) (hε : 0 < ε) (hη : 0 < η) :
    0 < count d R ε η := by
  have ht := length_pos hd hr
  have hb : 0 < budget d (length d R) (ε/16) (confidence η) := by
    unfold budget confidence
    positivity
  exact_mod_cast hb.trans_le (length_budget d R ε η)

theorem length_le_target (d R : ℕ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    (length d R : ℝ) ≤ target d R ε := by
  rw [target, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (le_max_left _ _)
  have ht : (length d R : ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast min_le_right R (d^2)
  exact (mul_le_of_le_one_right (by positivity) (by nlinarith : ε^2 ≤ 1)).trans ht

theorem block_le_target (hd : 0 < d) (R : ℕ) (ε : ℝ) :
    ((d:ℝ)^3 / Real.sqrt (length d R)) / ε^2 ≤ target d R ε := by
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rcases le_total R (d^2) with h | h
  · rw [length, min_eq_left h]
    exact le_max_right _ _
  · rw [length, min_eq_right h, Nat.cast_pow, Real.sqrt_sq (by positivity)]
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    field_simp

theorem count_bound (hd : 0 < d) (hr : 0 < R) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hη : 0 < η) :
    (count d R ε η : ℝ) * length d R ≤ constant η * target d R ε := by
  have ht := length_pos hd hr
  have hc : 0 < confidence η := by unfold confidence; positivity
  have hb : 0 ≤ budget d (length d R) (ε/16) (confidence η) := by
    unfold budget
    positivity
  calc
    _ ≤ (budget d (length d R) (ε/16) (confidence η) + 1) * length d R :=
      mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hb).le (by positivity)
    _ = (16384 * (confidence η + 8)) * (((d:ℝ)^3 / Real.sqrt (length d R)) / ε^2) +
        length d R := by
      unfold budget
      field_simp
      ring
    _ ≤ (16384 * (confidence η + 8)) * target d R ε + target d R ε :=
      add_le_add (mul_le_mul_of_nonneg_left (block_le_target hd R ε) (by positivity))
        (length_le_target d R hε hε')
    _ = _ := by rw [constant, add_mul, one_mul]

#print axioms count_pos
#print axioms count_bound

end QuantumLearning.Block.Learn
