import LearnBridgeProjBias

/-!
# The centered part of the projected estimate at every even moment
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

def envelope (T : Tuning M G) (ι : Type) [Fintype ι] (j : ℕ) :=
  2 * (Original.dimension ι ^ (2*j) * rawFactor T ι (2*j))

variable [Nonempty ι]

theorem envelope_nn (T : Tuning M G) (ι : Type) [Fintype ι] [Nonempty ι] (j : ℕ) :
    0 ≤ envelope T ι j := by
  have := rawFactor_pos T ι (2*j)
  unfold envelope Original.dimension
  positivity

theorem sample_bound (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (hm : 0 < m) (i : Index ℓ) (j : ℕ) :
    (sample B T P m i).avg (fun x => Original.size (Original.read B T x - field P ℓ i)^(2*j)) ≤
      envelope T ι j * variance B P m i.val ^ j := by
  have hv := intensity_nn B P i.val
  have he := rawFactor_pos T ι (2*j)
  refine (Original.original_moment B T P i.val j hm).trans ?_
  rw [envelope,mul_comm (2:ℝ),mul_assoc _ 2]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold Original.dimension; positivity)
  rw [pow_mul (1/m),two_mul]
  exact add_le_add (pow_le_pow_left₀ (div_nonneg hv hm.le)
    (le_add_of_nonneg_right (sq_nonneg _)) j) (pow_le_pow_left₀
      (sq_nonneg _) (le_add_of_nonneg_left (div_nonneg hv hm.le)) j)

def variableCost (T : Tuning M G) (ι : Type) [Fintype ι] (s : ℝ) (j : ℕ) :=
  noiseCost ι (envelope T ι) j * varianceCost M s ^ j

theorem variableCost_nn (T : Tuning M G) (hm : 0 ≤ M) (s : ℝ) (j : ℕ) :
    0 ≤ variableCost T ι s j :=
  mul_nonneg (noiseCost_nn ι (envelope_nn T ι) j) (pow_nonneg (varianceCost_nn hm s) _)

theorem centered_noise (hp : Moment P s) (hs : 1 < s) (ht : 0 < t)
    (h : Enough B s t m ℓ) (T : Tuning M G) (a : Index ℓ) (j : ℕ) :
    (independent (sample B T P m (ℓ := ℓ))).avg (fun w =>
      Original.size (random (sample B T P m) (Original.read B T) s a w) ^ (2*j)) ≤
      variableCost T ι s j * (t^(2*j)/size ℓ^j) := by
  have he := envelope_nn T ι
  have hv (i : Index ℓ) := variance_nn B P h.pos i.val
  refine (variable_bound (sample B T P m) (Original.read B T) (field P ℓ) (envelope T ι)
    (fun i => variance B P m i.val) he hv (sample_bound B T P h.pos) s a j).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hv i))
    (projected_variance hp hs ht h a) j) (noiseCost_nn ι he j)).trans_eq ?_
  rw [mul_pow,div_pow,pow_mul,variableCost,mul_assoc]

#print axioms centered_noise

end Project
end Dark
end QuantumLearning.Stationary
