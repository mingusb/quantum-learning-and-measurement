import LearnBridgeBiasEstimate
import LearnBridgeRawBernstein
import LearnBridgeDarkRaw

/-!
# Unbiased rescaled proportions and their variances
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Original
open ProductTest Samples Wick.Readout
open Wick.Inverse (mix_ofReal mix_sub mix_add mix_left mix_right mix_div mix_const)
open scoped Classical
variable {X : Type} [Fintype X] {L : Law X} {k j : ℕ}
    {z : Set.Icc (0:ℝ) 1} {B : BinaryDevice} {ι : Type} [Fintype ι]
    {M G t u v w A R : ℝ} {T : Tuning M G} {P : Spectrum ι M} {n : ℤ}

open Calibration (coin iid total coin_mean total_mean)

theorem centered (B : BinaryDevice) (z : Set.Icc (0:ℝ) 1) (hk : 0 < k) (y : Outcomes k) :
    raw B y - z.val = total (residual (seen B z)) y * (k*B.κ)⁻¹ := by
  have hκ := B.contrast
  rw [← div_eq_mul_inv,eq_div_iff (by positivity),mul_comm,raw_error B z hk]
  simp only [count,total,Samples.residual,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem unbiased (B : BinaryDevice) (z : Set.Icc (0:ℝ) 1) (hk : 0 < k) :
    (shots B z k).avg (raw B) = z.val := by
  apply sub_eq_zero.mp
  rw [← Law.const (shots B z k) z.val,← Law.sub]
  simp_rw [centered B z hk,Law.right]
  rw [shots,total_mean (show (coin (seen B z)).avg (residual (seen B z)) = 0 from coin_mean _),
    zero_mul]

theorem second (B : BinaryDevice) (z : Set.Icc (0:ℝ) 1) (hk : 0 < k) :
    (shots B z k).avg (fun y => (raw B y - z.val)^2) ≤ (B.ρ+z.val)/(k*B.κ) := by
  simp_rw [centered B z hk,mul_pow,Law.right]
  have he := moment_two
    (show (coin (seen B z)).avg (residual (seen B z)) = 0 from coin_mean _) k
  rw [residual_two] at he
  unfold Samples.moment at he
  rw [shots,he]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_self _ (sq_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _)).trans_eq ?_
  have := B.contrast
  rw [seen_value]
  field_simp

theorem menu_mean (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ)
    (hk : 0 < k) (i : Menu ι) :
    (observe B T P n k).avg (fun y => raw B (y i)) = (ideal T P n i).val :=
  (independent_one (Y := fun _ : Menu ι => Outcomes k)
    (fun i => shots B (ideal T P n i) k) i (raw B)).trans (unbiased _ _ hk)

theorem menu_second (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ)
    (hk : 0 < k) (i : Menu ι) :
    (observe B T P n k).avg (fun y => (raw B (y i)-(ideal T P n i).val)^2) ≤
      (B.ρ+(ideal T P n i).val)/(k*B.κ) :=
  (independent_one (Y := fun _ : Menu ι => Outcomes k)
    (fun i => shots B (ideal T P n i) k) i
    (fun y => (raw B y-(ideal T P n i).val)^2)).trans_le (second _ _ hk)

#print axioms menu_mean
#print axioms menu_second

end Original
end Dark
end QuantumLearning.Stationary
