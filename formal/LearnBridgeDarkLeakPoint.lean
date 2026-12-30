import LearnBridgeDarkLeak

/-!
# One integrable estimate for both sides of the band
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

namespace Leak

theorem error (hs : 0 < s) (hℓ : ℓ ≠ 0) (hn : n ∈ shell ℓ) (w : ℝ) :
    |weight n w - smooth s n w| ≤
      (cap s / size ℓ * profile s w + weight n w * profile s w) / dyad ℓ s := by
  have hp := zero_le_one.trans (profile_one s w)
  have hw := weight_pos n w
  have hb := size_pos ℓ
  have hd := dyad_pos ℓ s
  have hc := cap_pos s
  rw [add_div]
  rcases le_total |w| (size ℓ) with h | h
  · exact (low_error hs hℓ hn h).trans (le_add_of_nonneg_right (by positivity))
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hw,add_comm (weight n w)]
  refine add_le_add ((smooth_high hs hb (shell_frequency hℓ hn) h).trans ?_) ?_
  · rw [← mul_div_assoc]
    have h₂ : size ℓ ≤ size ℓ ^ 2 := le_self_pow₀ (size_one ℓ) (by decide)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hc.le hb h₂) hp) hd.le
  have he : dyad ℓ s ≤ profile s w :=
    (Real.rpow_le_rpow hb.le h hs.le).trans (le_add_of_nonneg_left zero_le_one)
  exact (le_div_iff₀ hd).mpr (mul_le_mul_of_nonneg_left he hw)

theorem smooth_continuous (s : ℝ) (n : ℤ) : Continuous (smooth s n) := by
  unfold smooth numerator partialSum
  fun_prop

def filter (P : Spectrum ι M) (s : ℝ) (n : ℤ) (i j : ι) (w : ℝ) :=
  (smooth s n w : ℂ) * P.entry i j w

def coefficient (P : Spectrum ι M) (s : ℝ) (n : ℤ) (i j : ι) :=
  ∫ w, filter P s n i j w ∂P.ν

theorem filter_bound (P : Spectrum ι M) (s : ℝ) (n : ℤ) (i j : ι) :
    ∀ᵐ w ∂P.ν, ‖filter P s n i j w‖ ≤ |smooth s n w| := by
  filter_upwards [P.entry_le i j] with w hw
  rw [filter,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) hw

theorem filter_majorant (P : Spectrum ι M) (hs : 0 < s) (h : 1 ≤ b) (hn : b ≤ |(n:ℝ)|)
    (i j : ι) :
    ∀ᵐ w ∂P.ν, ‖filter P s n i j w‖ ≤ cap s / b^2 * profile s w := by
  filter_upwards [filter_bound P s n i j] with w hw
  exact hw.trans (smooth_all hs h hn w)

theorem filter_int (hp : Moment P s) (hs : 0 < s) (hn : 1 ≤ |(n:ℝ)|) (i j : ι) :
    Integrable (filter P s n i j) P.ν := by
  exact (hp.integrable.const_mul (cap s / 1^2)).mono'
    (((smooth_continuous s n).ofReal.stronglyMeasurable.mul
      (P.entry_strong i j)).aestronglyMeasurable)
    (filter_majorant P hs le_rfl hn i j)

#print axioms error
#print axioms filter_int

end Leak
end Dark
end QuantumLearning.Stationary
