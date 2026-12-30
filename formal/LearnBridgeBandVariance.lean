import LearnBridgeBandBudget

/-!
# The two powers in the fourth-moment bound are summable even at order one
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

def groupLoss (σ δ : ℝ) (J j : ℕ) :=
  (1/(stretch σ j * (countAt σ δ J j : ℝ)^2) + 1/(countAt σ δ J j : ℝ)^3) *
    (1 / dyad j σ)

theorem groupLoss_nonneg (σ δ : ℝ) (J j : ℕ) : 0 ≤ groupLoss σ δ J j := by
  have h := stretch_pos σ j
  have hh := dyad_pos j σ
  unfold groupLoss
  positivity

theorem base_loss (hd : 0 < δ) (J j : ℕ) (σ : ℝ) :
    1/(stretch σ j * (countAt σ δ J j : ℝ)^2) * (1 / dyad j σ) ≤
      δ^4 * (1 / half j) := by
  have hz := size_pos j
  have hx := dyad_pos j σ
  have hq := quarter_pos j
  have hw := half_pos j
  refine (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le
    (mul_pos (stretch_pos _ _) (sq_pos_of_pos (base_pos σ hd j)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (base_pos σ hd j).le (base_le hd) 2)
      (stretch_pos _ _).le)) (one_div_nonneg.mpr hx.le)).trans_eq ?_
  rw [stretch,base,← half_sq j,← quarter_sq j]
  field_simp

theorem shape (j : ℕ) (σ : ℝ) :
    dyad j (3/2-σ) = (half j)^3 / dyad j σ := by
  rw [dyad_sub,show (3:ℝ)/2 = 1/2 + 1/2 + 1/2 by norm_num,dyad_add,dyad_add,half]
  ring

theorem Design.extra_loss (h : Design σ δ J) (j : ℕ) :
    1/(countAt σ δ J j : ℝ)^3 * (1 / dyad j σ) ≤
      δ^4 * (dyad j (3/2-σ) / dyad J (3/2-σ)) := by
  have hd := h.accuracy
  have hx := dyad_pos j σ
  have hX := dyad_pos J σ
  have hy := half_pos j
  have hY := half_pos J
  refine (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le
    (pow_pos (extra_pos hd J j) 3)
    (pow_le_pow_left₀ (extra_pos hd J j).le (extra_le hd) 3))
    (one_div_nonneg.mpr hx.le)).trans ?_
  rw [extra,shape,shape]
  field_simp
  linarith [h.reach]

theorem Design.group_loss (h : Design σ δ J) (j : ℕ) :
    groupLoss σ δ J j ≤ δ^4 *
      (1 / half j + dyad j (3/2-σ) / dyad J (3/2-σ)) := by
  rw [groupLoss,add_mul,mul_add]
  exact add_le_add (base_loss h.accuracy J j σ) (h.extra_loss j)

def lossSeries (σ : ℝ) := geom (1/2) + geom (3/2-σ)

theorem lossSeries_pos (h : σ ≤ 1) : 0 < lossSeries σ :=
  add_pos (geom_pos (by norm_num)) (geom_pos (by linarith))

theorem Design.sum4 (h : Design σ δ J) :
    ∑ j ∈ range (J+1), groupLoss σ δ J j ≤ δ^4 * lossSeries σ := by
  refine (sum_le_sum fun j _ => h.group_loss j).trans ?_
  rw [← mul_sum,sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (geom_sum _ (by norm_num : (0:ℝ) < 1/2))
    (geom_reverse _ (by linarith [h.upper] : 0 < 3/2-σ))) (by positivity)

#print axioms Design.group_loss
#print axioms Design.sum4

end Bands
end QuantumLearning.Stationary
