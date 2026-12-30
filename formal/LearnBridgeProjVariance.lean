import LearnBridgeProjBatch

/-!
# Integrated noisy variances and the projected scale on one band
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {p : ℕ}

variable {m : ℝ}

theorem Enough.inverse (h : Enough B s t m ℓ) (ht : 0 < t) : 1/m ≤ t :=
  (div_le_iff₀ h.pos).mpr ((div_le_iff₀' ht).mp h.inv)

theorem Enough.intensity (h : Enough B s t m ℓ) (ht : 0 < t) :
    (B.ρ + height s ℓ)/m ≤ t^2 :=
  (div_le_iff₀ h.pos).mpr ((div_le_iff₀' (by positivity : 0 < t^2)).mp h.var)

def variance (B : BinaryDevice) (P : Spectrum ι M) (m : ℝ) (n : ℤ) :=
  intensity B P n / m + (1/m)^2

theorem variance_nn (B : BinaryDevice) (P : Spectrum ι M) (hm : 0 < m) (n : ℤ) :
    0 ≤ variance B P m n :=
  add_nonneg (div_nonneg (intensity_nn _ _ _) hm.le) (sq_nonneg _)

theorem total_variance (hp : Moment P s) (hs : 1 < s) (ht : 0 < t) (h : Enough B s t m ℓ) :
    ∑ i : Index ℓ, variance B P m i.val ≤ (intensityCost M + 4) * size ℓ * t^2 := by
  have hz := size_pos ℓ
  have hm := h.pos
  have hc := intensityCost_nn P.nonneg
  simp only [variance,sum_add_distrib,← sum_div,sum_const,card_univ,nsmul_eq_mul]
  rw [add_mul,add_mul (_ * size ℓ)]
  refine add_le_add ?_ (mul_le_mul (card _) (pow_le_pow_left₀
    (by positivity) (h.inverse ht) 2) (sq_nonneg _) (by positivity))
  refine (div_le_div_of_nonneg_right (total_intensity B hp hs ℓ) hm.le).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h.intensity ht) (by positivity)

def varianceCost (M s : ℝ) := amplification s ^ 2 * (intensityCost M + 4)

theorem varianceCost_nn (hm : 0 ≤ M) (s : ℝ) : 0 ≤ varianceCost M s :=
  mul_nonneg (sq_nonneg _) (add_nonneg (intensityCost_nn hm) (by norm_num))

theorem projected_variance (hp : Moment P s) (hs : 1 < s) (ht : 0 < t)
    (h : Enough B s t m ℓ) (a : Index ℓ) :
    ∑ i : Index ℓ, entry s a i ^ 2 * variance B P m i.val ≤
      varianceCost M s * (t^2 / size ℓ) := by
  have hz := size_pos ℓ
  have he (i : Index ℓ) : entry s a i ^ 2 ≤ (amplification s / size ℓ)^2 :=
    (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (bound s a i) 2)
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (he i) (variance_nn B P h.pos i.val)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (total_variance hp hs ht h)
    (sq_nonneg (amplification s / size ℓ))).trans_eq ?_
  rw [varianceCost]
  field_simp

#print axioms projected_variance

end Project
end Dark
end QuantumLearning.Stationary
