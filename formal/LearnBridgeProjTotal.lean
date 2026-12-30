import LearnBridgeProjGain

/-!
# Projected loss on each band and summed over the entire observation frame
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

variable {δ C : ℝ} {p J N : ℕ} {S : Finset ℤ}

variable [Nonempty ι]

theorem risk_gain (B : BinaryDevice) (T : Tuning M G) (hp : Moment P s)
    (hd : Cover s δ J) (hj : Strong s (2*j)) (ht : 0 < t) (hle : t ≤ δ) (ℓ : ℕ) :
    ∑ a : Index ℓ, risk B T P s t j a ≤
      4 * projectionCost T ι s j * (gain s j J ℓ * t^(2*j)) := by
  have hc := projectionCost_nn (ι := ι) T P.nonneg s j
  have hz := size_pos ℓ
  have hj' := (hj.exponent hd.positive).1
  refine (sum_le_sum fun a _ => pointwise B T hp ht (hle.trans hd.small)
    (by omega : 1 ≤ j) a).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (card ℓ)
    (by positivity : 0 ≤ projectionCost T ι s j * (t^(2*j)/size ℓ^j + t^(3*j)))).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (aggregate hd hj ht hle ℓ) (by positivity)

def bandCost (T : Tuning M G) (ι : Type) [Fintype ι] (s : ℝ) (j : ℕ) :=
  4 * projectionCost T ι s j * (1 + ((2:ℝ)^s)^j)

theorem risk_band (B : BinaryDevice) (T : Tuning M G) (hp : Moment P s)
    (hd : Cover s δ J) (hj : Strong s (2*j)) (hℓ : ℓ ≤ J) :
    ∑ a : Index ℓ, risk B T P s (quota s δ J ℓ) j a ≤
      bandCost T ι s j * quota s δ J ℓ ^ (2*j) := by
  have hc := projectionCost_nn (ι := ι) T P.nonneg s j
  have ht := quota_pos s hd.accuracy J ℓ
  refine (risk_gain B T hp hd hj ht (quota_le hd.positive hd.accuracy hℓ) ℓ).trans ?_
  rw [bandCost,mul_assoc (4 * projectionCost _ _ _ _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (gain_le s j hℓ) (by positivity)) (by positivity)

theorem risk_total (B : BinaryDevice) (T : Tuning M G) (hp : Moment P s)
    (hd : Cover s δ J) (hj : Strong s (2*j)) :
    ∑ ℓ ∈ range (J+1), ∑ a : Index ℓ, risk B T P s (quota s δ J ℓ) j a ≤
      bandCost T ι s j * geom 1 * δ^(2*j) := by
  have hc := projectionCost_nn (ι := ι) T P.nonneg s j
  have hδ := hd.accuracy
  have he (ℓ : ℕ) (hℓ : ℓ ∈ range (J+1)) :
      ∑ a : Index ℓ, risk B T P s (quota s δ J ℓ) j a ≤
        4 * projectionCost T ι s j * (gain s j J ℓ * δ^(2*j)) := by
    have ht := quota_pos s hδ J ℓ
    have hx := quota_le hd.positive hδ (Nat.le_of_lt_succ (mem_range.mp hℓ))
    exact (risk_gain B T hp hd hj ht hx ℓ).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hx _) (gain_nn _ _ _ _)) (by positivity))
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum,← sum_mul,← mul_assoc,bandCost,mul_assoc (4 * projectionCost _ _ _ _) _ (geom 1)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sum_gain s j J) (by positivity)) (by positivity)

#print axioms risk_band
#print axioms risk_total

end Project
end Dark
end QuantumLearning.Stationary
