import LearnBridgeProjNorm
import LearnBridgeDarkThreshold

/-!
# Exact original allocation with the quarter of the capped moment order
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

def beta (s : ℝ) := Bands.order s / 4

theorem beta_pos (hs : 0 < s) : 0 < beta s := div_pos (order_pos hs) (by norm_num)

def quota (s δ : ℝ) (J ℓ : ℕ) := max (δ / dyad ℓ (beta s)) (coarse δ J ℓ)

theorem quota_eq (s : ℝ) (hδ : 0 < δ) (J ℓ : ℕ) :
    quota s δ J ℓ =
      δ * max ((size ℓ)^(-beta s)) ((size ℓ / size J)^((1:ℝ)/4)) := by
  rw [mul_max_of_nonneg _ _ hδ.le,Real.div_rpow (size_pos _).le (size_pos _).le,
    Real.rpow_neg (size_pos _).le,← div_eq_mul_inv]
  rfl

theorem quota_pos (s : ℝ) (hδ : 0 < δ) (J ℓ : ℕ) :
    0 < quota s δ J ℓ :=
  (coarse_pos hδ J ℓ).trans_le (le_max_right _ _)

theorem quota_le (hs : 0 < s) (hδ : 0 < δ) (h : ℓ ≤ J) :
    quota s δ J ℓ ≤ δ :=
  max_le (div_le_self hδ.le (dyad_lower _ (beta_pos hs).le)) (coarse_le hδ h)

def loss (P : Spectrum ι M) (s δ : ℝ) (p J ℓ : ℕ) (a : Index ℓ) :=
  min (quota s δ J ℓ ^ p)
    (quota s δ J ℓ ^ (p-1) * Original.size (residual s P ℓ a))

theorem residualCost_nn (ι : Type) [Fintype ι] (hm : 0 ≤ M) (s : ℝ) :
    0 ≤ residualCost ι M s := by
  have := Leak.scale_nonneg ι hm s
  have := amp_nn s
  unfold residualCost Original.dimension
  positivity

theorem cheap (ℓ p : ℕ) (s δ : ℝ) :
    size ℓ * (δ / dyad ℓ (beta s))^p =
      δ^p * (1 / dyad ℓ (p * beta s - 1)) := by
  have hb := size_pos ℓ
  have hc := dyad_pos ℓ (p * beta s)
  rw [div_pow,dyad_pow,dyad_sub,dyad_one]
  field_simp

theorem loss_band [Nonempty ι] (hP : Moment P s) (hd : Cover s δ J) (ℓ p : ℕ) :
    ∑ i, loss P s δ (p+1) J ℓ i ≤
      4 * δ^(p+1) * (1 / dyad ℓ (↑(p+1:ℕ) * beta s - 1)) +
      residualCost ι M s * δ^(p+1) * (dyad ℓ (p/4-s) / dyad J (p/4-s)) := by
  have hs := hd.positive
  have hδ := hd.accuracy
  have hc := coarse_pos hδ J ℓ
  have hb := residualCost_nn ι P.nonneg s
  have hx := dyad_pos ℓ (p/4-s)
  have hy := dyad_pos J (p/4-s)
  have hh := dyad_pos ℓ (beta s)
  rcases le_total (coarse δ J ℓ) (δ / dyad ℓ (beta s)) with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    refine (sum_le_sum (g := fun _ => (δ / dyad ℓ (beta s))^(p+1)) ?_).trans ?_
    · intro i _
      rw [loss,quota,max_eq_left h]
      exact min_le_left _ _
    rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc,← cheap,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (card ℓ) (by positivity)
  have hh' := dyad_pos ℓ (↑(p+1:ℕ)*beta s-1)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  refine (sum_le_sum (g := fun i => coarse δ J ℓ ^ p * Original.size (residual s P ℓ i)) ?_).trans ?_
  · intro i _
    rw [loss,quota,max_eq_right h,Nat.add_sub_cancel]
    exact min_le_right _ _
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (leak hP hs ℓ) (pow_nonneg hc.le p)).trans ?_
  rw [mul_assoc (residualCost _ _ _),mul_div_assoc',mul_comm _ (residualCost _ _ _),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (coarse_cost hd ℓ p) hb

#print axioms quota_eq
#print axioms loss_band

end Project
end Dark
end QuantumLearning.Stationary
