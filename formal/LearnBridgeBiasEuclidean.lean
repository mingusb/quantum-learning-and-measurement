import LearnBridgeBiasMoments

/-!
# The stated Euclidean convention and ceiling count in effective preparations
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

def size (F : Feature ι) := √(∑ i, ‖F i‖^2)

def dimension (ι : Type) [Fintype ι] := √(Fintype.card (Index ι) : ℝ)

def repetitions (B : BinaryDevice) (m : ℝ) := ⌈m/B.κ⌉₊

theorem size_nonneg (F : Feature ι) : 0 ≤ size F := Real.sqrt_nonneg _

theorem norm_size (F : Feature ι) : ‖F‖ ≤ size F := by
  refine (pi_norm_le_iff_of_nonneg (size_nonneg F)).mpr fun i => Real.le_sqrt_of_sq_le ?_
  exact single_le_sum (f := fun j => ‖F j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem size_upper (F : Feature ι) : size F ≤ dimension ι * ‖F‖ := by
  rw [dimension,← Real.sqrt_sq (norm_nonneg F),← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ((sum_le_sum (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm F i) 2)).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem effective (B : BinaryDevice) (m : ℝ) : m ≤ repetitions B m * B.κ :=
  (div_le_iff₀ B.contrast).mp (Nat.le_ceil _)

theorem enough (B : BinaryDevice) {m : ℝ} (hm : 0 < m) : 0 < repetitions B m :=
  Nat.ceil_pos.mpr (div_pos hm B.contrast)

theorem original_bias (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (n : ℤ) {m : ℝ} (hm : 0 < m) :
    size (mean (observe B T P n (repetitions B m)) (read B T) - target P n) ≤
      (dimension ι * biasCost T) * √((B.ρ+P.both n)*(1+B.ρ))/m := by
  have := biasCost_pos T
  have hd : 0 ≤ dimension ι := Real.sqrt_nonneg _
  refine (size_upper _).trans
    ((mul_le_mul_of_nonneg_left (bias B T P n (enough _ hm)) hd).trans ?_)
  rw [← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_left (by positivity) hm (effective B m)

theorem original_moment [Nonempty ι] (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (n : ℤ) (j : ℕ) {m : ℝ} (hm : 0 < m) :
    (observe B T P n (repetitions B m)).avg (fun y => size (read B T y - target P n)^(2*j)) ≤
      (dimension ι ^ (2*j) * rawFactor T ι (2*j)) *
        (((B.ρ+P.both n)/m)^j + (1/m)^(2*j)) := by
  refine (Law.mono _ (fun y =>
    pow_le_pow_left₀ (size_nonneg _) (size_upper (read B T y - target P n)) (2*j))).trans ?_
  simp only [mul_pow,Law.left]
  have hd : 0 ≤ dimension ι := Real.sqrt_nonneg _
  have ht := rawFactor_pos T ι (2*j)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((raw_bound _ _ _ _ j (enough _ hm)).trans
    (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) ht.le)) (by positivity)
  · have hp := add_nonneg B.rho_nonneg (P.both_nonneg n)
    exact pow_le_pow_left₀ (by have := B.contrast; positivity)
      (div_le_div_of_nonneg_left hp hm (effective B m)) _
  exact pow_le_pow_left₀ (by have := B.contrast; positivity)
    (div_le_div_of_nonneg_left zero_le_one hm (effective B m)) _

#print axioms original_bias
#print axioms original_moment

end Original
end Dark
end QuantumLearning.Stationary
