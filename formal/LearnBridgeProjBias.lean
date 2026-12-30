import LearnBridgeProjSkew

/-!
# Suppression of the raw bias by the exact first-batch sample allocation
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

def biasConstant (T : Tuning M G) (ι : Type) [Fintype ι] (s : ℝ) :=
  Original.dimension ι ^ 2 * (amplification s ^ 2 * (4 * (shiftCost T ι * intensityCost M * 2)))

theorem biasConstant_nn (T : Tuning M G) (ι : Type) [Fintype ι] (hm : 0 ≤ M) (s : ℝ) :
    0 ≤ biasConstant T ι s := by
  have := shiftCost_nn T ι
  have := intensityCost_nn hm
  unfold biasConstant
  positivity

theorem bias_projected (hp : Moment P s) (hs : 1 < s) (ht : 0 < t) (ht' : t ≤ 1)
    (h : Enough B s t m ℓ) (T : Tuning M G) (a : Index ℓ) :
    Original.size (project s (shift B T P m) a)^2 ≤ biasConstant T ι s * t^3 := by
  have hz := size_pos ℓ
  have hc := shiftCost_nn T ι
  have hx := intensityCost_nn P.nonneg
  have hd : 0 ≤ Original.dimension ι := Real.sqrt_nonneg _
  have hu := (Original.size_upper _).trans
    (mul_le_mul_of_nonneg_left (project_norm s (shift B T P m) a) hd)
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Index ℓ => (1:ℝ))
    (fun i => ‖shift B T P m i‖)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at cs
  have hh := cs.trans (mul_le_mul (card ℓ) (total_shift hp hs ht ht' h T)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  refine (pow_le_pow_left₀ (Original.size_nonneg _) hu 2).trans ?_
  rw [mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (sq_nonneg (amplification s / size ℓ))) (sq_nonneg (Original.dimension ι))).trans_eq ?_
  rw [biasConstant]
  field_simp

theorem bias_power (hp : Moment P s) (hs : 1 < s) (ht : 0 < t) (ht' : t ≤ 1)
    (h : Enough B s t m ℓ) (T : Tuning M G) (a : Index ℓ) (j : ℕ) :
    Original.size (project s (shift B T P m) a)^(2*j) ≤
      biasConstant T ι s ^ j * t^(3*j) := by
  rw [pow_mul,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) (bias_projected hp hs ht ht' h T a) j

#print axioms bias_projected
#print axioms bias_power

end Project
end Dark
end QuantumLearning.Stationary
