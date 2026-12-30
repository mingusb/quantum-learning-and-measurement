import LearnBridgeProjQuota

/-!
# Geometric summation of the original Euclidean threshold losses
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

def Strong (s : ℝ) (p : ℕ) := max (8/Bands.order s) (1+4*s) < p

theorem Strong.large (h : Strong s p) : 1+4*s < p :=
  (le_max_right _ _).trans_lt h

theorem Strong.minor (h : Strong s p) (hs : 0 < s) : 2 < p * beta s := by
  have hv := (div_lt_iff₀ (order_pos hs)).mp ((le_max_left _ _).trans_lt h)
  unfold beta
  linarith

theorem Strong.one (h : Strong s p) (hs : 0 < s) : 1 ≤ p := by
  have hu : (1:ℝ) < p := by linarith [h.large]
  exact_mod_cast hu.le

def thresholdCost (ι : Type) [Fintype ι] (M s : ℝ) (p : ℕ) :=
  4 * geom (p*beta s - 1) + residualCost ι M s * geom (((p:ℝ)-1)/4-s)

theorem threshold [Nonempty ι] (hP : Moment P s) (hd : Cover s δ J) (hp : Strong s p) :
    ∑ ℓ ∈ range (J+1), ∑ a, loss P s δ p J ℓ a ≤ thresholdCost ι M s p * δ^p := by
  have hs := hd.positive
  have hb := residualCost_nn ι P.nonneg s
  have hδ := hd.accuracy
  have hh := hp.minor hs
  have h := hp.large
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hp.one hs))
  have ht : 0 < (p:ℝ)/4-s := by push_cast at h; linarith
  have hu : 0 < (↑(p+1:ℕ):ℝ)*beta s - 1 := by linarith
  refine (sum_le_sum fun ℓ _ => loss_band hP hd ℓ p).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (geom_sum (J+1) hu) (by positivity : 0 ≤ 4 * δ^(p+1)))
    (mul_le_mul_of_nonneg_left (geom_reverse J ht)
      (by positivity : 0 ≤ residualCost ι M s * δ^(p+1)))).trans_eq ?_
  rw [thresholdCost,show (↑(p+1:ℕ):ℝ)-1 = p by push_cast; ring]
  simp only [Nat.succ_eq_add_one]
  ring

#print axioms threshold

end Project
end Dark
end QuantumLearning.Stationary
