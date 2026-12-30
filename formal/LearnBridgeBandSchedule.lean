import LearnBridgeBandCutoff

/-!
# Actual integer counts for the two calibration batches
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Bands

variable {j J K : ℕ} {σ B A L ε δ C : ℝ} {S : Finset ℤ}
  {P Q : Spectrum ι M}

def half (j : ℕ) := dyad j (1/2)
def quarter (j : ℕ) := dyad j (1/4)

theorem half_pos (j : ℕ) : 0 < half j := dyad_pos _ _
theorem quarter_pos (j : ℕ) : 0 < quarter j := dyad_pos _ _
theorem quarter_sq (j : ℕ) : (quarter j)^2 = half j := by
  rw [quarter,sq,← dyad_add,half]
  norm_num

theorem half_sq (j : ℕ) : (half j)^2 = size j := by
  rw [half,sq,← dyad_add,← dyad_one j]
  norm_num

theorem half_mono : Monotone half := fun _ _ h => dyad_mono h (by norm_num)

def stretch (σ : ℝ) (j : ℕ) := size j * dyad j σ

theorem stretch_pos (σ : ℝ) (j : ℕ) : 0 < stretch σ j :=
  mul_pos (size_pos _) (dyad_pos _ _)

def base (σ δ : ℝ) (j : ℕ) := 1 / (δ^2 * dyad j σ * quarter j)
def extra (δ : ℝ) (J j : ℕ) := half J / (δ * half j)
def countAt (σ δ : ℝ) (J j : ℕ) := ⌈base σ δ j + extra δ J j⌉₊

theorem base_pos (σ : ℝ) (hd : 0 < δ) (j : ℕ) : 0 < base σ δ j :=
  one_div_pos.mpr (mul_pos (mul_pos (sq_pos_of_pos hd) (dyad_pos _ _)) (quarter_pos _))

theorem extra_pos (hd : 0 < δ) (J j : ℕ) : 0 < extra δ J j :=
  div_pos (half_pos _) (mul_pos hd (half_pos _))

theorem base_le (hd : 0 < δ) : base σ δ j ≤ (countAt σ δ J j : ℝ) :=
  (le_add_of_nonneg_right (extra_pos hd J j).le).trans (Nat.le_ceil _)

theorem extra_le (hd : 0 < δ) : extra δ J j ≤ (countAt σ δ J j : ℝ) :=
  (le_add_of_nonneg_left (base_pos σ hd j).le).trans (Nat.le_ceil _)

theorem count_pos (hd : 0 < δ) (σ : ℝ) (J j : ℕ) : 0 < countAt σ δ J j :=
  Nat.ceil_pos.mpr (add_pos (base_pos σ hd j) (extra_pos hd J j))

theorem Design.extra_one (h : Design σ δ J) (hj : j ≤ J) : 1 ≤ extra δ J j := by
  rw [extra,le_div_iff₀ (mul_pos h.accuracy (half_pos j)),one_mul]
  exact (mul_le_of_le_one_left (half_pos _).le h.small).trans (half_mono hj)

theorem Design.count_upper (h : Design σ δ J) (hj : j ≤ J) :
    (countAt σ δ J j : ℝ) ≤ base σ δ j + 2 * extra δ J j := by
  have hh := Nat.ceil_lt_add_one
    (add_pos (base_pos σ h.accuracy j) (extra_pos h.accuracy J j)).le
  unfold countAt
  linarith [h.extra_one hj]

#print axioms count_pos
#print axioms Design.count_upper

end Bands
end QuantumLearning.Stationary
