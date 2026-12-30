import LearnBridgeProjDrift

/-!
# Controlling the polynomial discrepancy by the final observed Euclidean errors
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

def difference (P Q : Spectrum ι M) (n : ℤ) := Original.size (target P n - target Q n)

theorem difference_nn (P Q : Spectrum ι M) (n : ℤ) : 0 ≤ difference P Q n :=
  Original.size_nonneg _

theorem difference_near (P Q : Spectrum ι M) (n : ℤ) :
    near (target P n) (target Q n) ≤ traceFactor ι * difference P Q n := by
  exact mul_le_mul_of_nonneg_left (Original.norm_size _)
    (by unfold traceFactor; positivity)

def last (P Q : Spectrum ι M) (p J : ℕ) := ∑ i : Index J, difference P Q i.val ^ p

theorem last_nn (P Q : Spectrum ι M) (p J : ℕ) : 0 ≤ last P Q p J :=
  sum_nonneg fun i _ => pow_nonneg (difference_nn P Q i.val) _

def finalCost (ι : Type) [Fintype ι] (M s : ℝ) (p : ℕ) :=
  3^p * (2 * bandFactor ι M s ^ p + traceFactor ι ^ p)

theorem finalCost_nn (ι : Type) [Fintype ι] (hM : 0 ≤ M) (s : ℝ) (p : ℕ) :
    0 ≤ finalCost ι M s p := by
  have := bandFactor_nonneg ι hM s
  unfold finalCost traceFactor
  positivity

theorem last_control (hP : Moment P s) (hQ : Moment Q s) (hd : Cover s δ J)
    (hJ : J ≠ 0) (hp : 1 ≤ p) :
    discrepancy P Q s p J ≤ finalCost ι M s p * (δ^p + last P Q p J) := by
  have ht : 0 ≤ traceFactor ι := by unfold traceFactor; positivity
  have hh (n : ℤ) : drift P Q s n ≤ Dark.residual P s n + Dark.residual Q s n +
      traceFactor ι * difference P Q n := by
    have hx := near_trans (base P s n) (target P n) (base Q s n)
    rw [near_symm (base P s n) (target P n)] at hx
    unfold Dark.residual drift
    linarith [near_trans (target P n) (target Q n) (base Q s n),difference_near P Q n]
  have hr (W : Spectrum ι M) (hW : Moment W s) :
      ∑ i : Index J, Dark.residual W s i.val ^ p ≤ (bandFactor ι M s * δ)^p :=
    (sum_power univ (fun i : Index J => Dark.residual W s i.val)
      (fun i => residual_nonneg W s i.val) hp).trans (pow_le_pow_left₀
        (sum_nonneg fun _ _ => residual_nonneg _ _ _) (residual_last hW hd hJ) p)
  refine (sum_le_sum fun i _ => power_three (drift_nn P Q s i.val)
    (residual_nonneg _ _ _) (residual_nonneg _ _ _)
    (mul_nonneg ht (difference_nn _ _ _)) (hh _) p).trans ?_
  simp only [← mul_sum,sum_add_distrib,mul_pow]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (hr P hP) (hr Q hQ)) (le_refl (traceFactor ι ^ p * last P Q p J)))
      (by positivity : (0:ℝ) ≤ 3^p)).trans ?_
  have hb := bandFactor_nonneg ι P.nonneg s
  have hl := last_nn P Q p J
  have hx := hd.accuracy
  rw [mul_pow,finalCost,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [mul_nonneg (pow_nonneg ht p) (pow_nonneg hx.le p),
    mul_nonneg (pow_nonneg hb p) hl]

#print axioms last_control

end Project
end Dark
end QuantumLearning.Stationary
