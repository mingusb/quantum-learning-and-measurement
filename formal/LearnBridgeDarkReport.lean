import LearnBridgeDarkDepth

/-!
# The reporting record and its moment bound conditional on the pilot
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

variable [Nonempty ι]

abbrev Report (T : Tuning M G) (ι : Type) [Fintype ι] (k : ℕ) :=
  Σ w : Outcomes k, Data ι (depth T ι w)

def reportLaw (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ) (k : ℕ) :
    Law (Report T ι k) :=
  joint (iid (coin (pilot B T P n)) k) (fun w => observe B T P n (depth T ι w))

def result (B : BinaryDevice) (r : Report T ι k) := recover B T r.2

def used (r : Report T ι k) := k + width ι * depth T ι r.1

theorem pilot_conditional (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ)
    (j : ℕ) (ht : 0 < t) (hk : 1 ≤ k * B.κ * t) (w : Outcomes k) :
    (observe B T P n (depth T ι w)).avg (fun y => near (recover B T y) (target P n)^j) ≤
      factor T ι j * t^j * (1 + envelope (pilot B T P n) w *
        extraScale T ι (pilot B T P n) k ^ j) := by
  obtain ⟨h₀,h₁⟩ := large_depth B T P n ht hk w
  have hk' : 0 < k := by
    rcases k.eq_zero_or_pos with he | he
    · norm_num [he] at hk
    exact he
  have hd : 0 < depth T ι w := repeats_pos hk' _ _
  have hA := factor_pos T ι j
  have he := extraScale_ge T ι (pilot B T P n) k
  have hp := zero_lt_one.trans_le he
  rcases le_total (k * (pilot B T P n).val/4) (count w) with h | h
  · refine (moments T j hd ht h₀ (h₁ h)).trans ?_
    exact le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (mul_nonneg (envelope_pos _ _).le (pow_nonneg hp.le _)))
  let a := extraScale T ι (pilot B T P n) k
  have hT := lt_of_lt_of_le ht (le_mul_of_one_le_right ht.le he)
  have h₂ : 1 ≤ (depth T ι w:ℝ)*B.κ*(t*a) := by
    rw [← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le h₀ he
  have h₃ : B.ρ + P.both n ≤ (depth T ι w:ℝ)*B.κ*(t*a)^2 := by
    refine (pilot_control B T P n ht hk).trans (le_trans (b := t*a) ?_ ?_)
    · unfold a extraScale
      linarith [mul_pos ht (liftFactor_pos T ι)]
    rw [sq,← mul_assoc]
    exact le_mul_of_one_le_left hT.le h₂
  refine (moments T j hd hT h₂ h₃).trans ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((le_mul_of_one_le_left (pow_nonneg hp.le _) (envelope_low w h)).trans
      (le_add_of_nonneg_left zero_le_one)) (by positivity)

#print axioms pilot_conditional

end Dark
end QuantumLearning.Stationary
