import LearnBridgeDarkFixed
import LearnBridgeBandGeometry

/-!
# Moment-weighted local powers and a uniform bound on the distant contribution
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples
open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0:ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

open Bands Spectrum
variable {J ℓ l : ℕ} {S : Finset ℤ} {σ α β C : ℝ}

def localPower (P : Spectrum ι M) (s : ℝ) (n : ℤ) :=
  ∫ w, weight n w * profile s w ∂P.ν

def reserve (P : Spectrum ι M) (s : ℝ) (n : ℤ) :=
  localPower P s n + localPower P s (-n)

theorem localPower_nonneg (P : Spectrum ι M) (s : ℝ) (n : ℤ) : 0 ≤ localPower P s n :=
  integral_nonneg fun w => mul_nonneg (weight_pos _ _) (zero_le_one.trans (profile_one s w))

theorem reserve_nonneg (P : Spectrum ι M) (s : ℝ) (n : ℤ) : 0 ≤ reserve P s n :=
  add_nonneg (localPower_nonneg _ _ _) (localPower_nonneg _ _ _)

theorem localPower_int (hp : Moment P s) (n : ℤ) :
    Integrable (fun w => weight n w * profile s w) P.ν := by
  refine hp.integrable.bdd_mul (c := 1)
    (weight_continuous n).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (weight_pos n w)]
  exact weight_le _ _

theorem localPower_sum (hp : Moment P s) (S : Finset ℤ) :
    ∑ n ∈ S, localPower P s n ≤ 2*M := by
  unfold localPower
  rw [← integral_finsetSum _ fun i _ => localPower_int hp i]
  refine (integral_mono (integrable_finsetSum _ (fun i _ => localPower_int hp i))
    (hp.integrable.const_mul 2) ?_).trans ?_
  · intro w
    simp only [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (profile_one s w))
    have ht : HasSum (fun n => weight n w) 2 := taper_sum w
    exact (ht.summable.sum_le_tsum _ (fun i _ => weight_pos i w)).trans_eq ht.tsum_eq
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hp.bound zero_le_two

theorem reserve_sum (hp : Moment P s) (S : Finset ℤ) :
    ∑ n ∈ S, reserve P s n ≤ 4*M := by
  simp only [reserve,sum_add_distrib]
  have hn := localPower_sum hp (S.image fun n => -n)
  rw [sum_image (fun _ _ _ _ h => neg_injective h)] at hn
  linarith [localPower_sum hp S]

theorem sum_power {V : Type} (S : Finset V) (f : V → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hj : 1 ≤ j) : ∑ i ∈ S, f i ^j ≤ (∑ i ∈ S, f i)^j := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  simp_rw [pow_succ]
  rw [mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hf i) (single_le_sum (f := f) (fun i _ => hf i) hi) j) (hf i)

theorem reserve_total (hp : Moment P s) (S : Finset ℤ) (j : ℕ) (hj : 1 ≤ j) :
    ∑ n ∈ S, reserve P s n ^j ≤ (4*M)^j := by
  refine le_trans ?_ (pow_le_pow_left₀
    (sum_nonneg fun n _ => reserve_nonneg P s n) (reserve_sum hp S) j)
  exact sum_power S _ (reserve_nonneg P s) hj

#print axioms localPower_sum
#print axioms reserve_total

end Dark
end QuantumLearning.Stationary
