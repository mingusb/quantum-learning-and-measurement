import LearnBridgeDarkStrength

/-!
# Large-residual failure is summable over the successive batches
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

variable [Nonempty ι] {U : Feature ι}

theorem keep_failure {y' : Data ι k} (ht : 0 < t) (hu : 2*threshold T ι*t ≤ near (target P n) U)
    (j : ℕ) :
    mark (¬ Keep B T t U y') * near (target P n) U ^ j ≤
      (4 / near (target P n) U)^j * near (recover B T y') (target P n) ^ (2*j) := by
  have ha := threshold_one T ι
  have hp : 0 < near (target P n) U := lt_of_lt_of_le (by
    have := zero_lt_one.trans_le ha
    positivity) hu
  by_cases hy : Keep B T t U y'
  · rw [mark_no (not_not.mpr hy),zero_mul]
    have := near_pos (recover B T y') (target P n)
    positivity
  rw [mark_yes hy,one_mul,pow_mul,← mul_pow]
  apply pow_le_pow_left₀ hp.le
  have he := near_trans (target P n) (recover B T y') U
  rw [near_symm (target P n) (recover B T y')] at he
  unfold Keep at hy
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hp).mpr
  nlinarith [pow_le_pow_left₀ hp.le
    (by linarith : near (target P n) U ≤ 2*near (recover B T y') (target P n)) 2]

theorem fail_large (j : ℕ) (hb : Budget B h t R D k)
    (h₀ : radius U ≤ h) (hu : 2*threshold T ι*t ≤ near (target P n) U) :
    (observe B T P n k).avg (fun y => mark (¬ Keep B T t U y)) * near (target P n) U ^ j ≤
      factor T ι (2*j) * (16*t/D)^j := by
  have ht := hb.accuracy
  have hu' : t ≤ near (target P n) U := by
    linarith [mul_le_mul_of_nonneg_right (threshold_one T ι) ht.le]
  have hp := ht.trans_le hu'
  have hd := zero_lt_one.trans_le hb.unit
  obtain ⟨he,he₀,he₁⟩ := hb.enlarge hu' (baseline_power P n h₀)
  rw [← Law.right]
  refine le_trans (Law.mono _ fun _ => keep_failure ht hu j) ?_
  rw [Law.left]
  refine (mul_le_mul_of_nonneg_left (moments T (2*j) hb.pos he he₀ he₁)
    (by positivity : 0 ≤ (4 / near (target P n) U)^j)).trans_eq ?_
  rw [mul_left_comm,pow_mul,← mul_pow,enlarged,Real.sq_sqrt (by positivity)]
  congr 2
  field_simp
  norm_num

#print axioms fail_large

end Dark
end QuantumLearning.Stationary
