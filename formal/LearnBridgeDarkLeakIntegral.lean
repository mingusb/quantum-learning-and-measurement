import LearnBridgeDarkLeakPoint

/-!
# Integrating the polynomial estimate against an arbitrary matrix spectrum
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

theorem coefficient_bound (hp : Moment P s) (hs : 0 < s) (h : 1 ≤ b) (hn : b ≤ |(n:ℝ)|)
    (i j : ι) :
    ‖coefficient P s n i j‖ ≤ cap s / b^2 * M := by
  refine (norm_integral_le_of_norm_le (hp.integrable.const_mul (cap s / b^2))
    (filter_majorant P hs h hn i j)).trans ?_
  rw [integral_const_mul]
  have := cap_pos s
  exact mul_le_mul_of_nonneg_left hp.bound (by positivity)

theorem coefficient_error (hp : Moment P s) (hs : 0 < s) (hℓ : ℓ ≠ 0)
    (hn : n ∈ shell ℓ) (i j : ι) :
    ‖P.mode i j n - coefficient P s n i j‖ ≤
      (cap s / size ℓ * M + localPower P s n) / dyad ℓ s := by
  have hk := filter_int hp hs ((size_one ℓ).trans (shell_frequency hℓ hn)) i j
  have he := hp.integrable.const_mul (cap s / size ℓ)
  have hw := localPower_int hp n
  rw [coefficient,Spectrum.mode,← integral_sub (P.mode_int i j n) hk]
  refine (norm_integral_le_of_norm_le ((he.add hw).div_const (dyad ℓ s)) ?_).trans ?_
  · filter_upwards [P.entry_le i j] with w h
    rw [filter,← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) h).trans (error hs hℓ hn w)
  simp only [Pi.add_apply]
  rw [integral_div,integral_add he hw,integral_const_mul]
  have := cap_pos s
  have := size_pos ℓ
  exact div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hp.bound (by positivity)) le_rfl) (dyad_pos _ _).le

def stencil (P : Spectrum ι M) (s : ℝ) (n : ℤ) : Feature ι :=
  fun i => coefficient P s (signed n i.1) i.2.1 i.2.2

theorem signed_abs (n : ℤ) (e : Bool) : |(signed n e : ℝ)| = |(n:ℝ)| := by
  cases e <;> simp [signed]

theorem signed_shell (hn : n ∈ shell ℓ) (e : Bool) : signed n e ∈ shell ℓ := by
  cases e <;> simp [signed,shell_negative,hn]

theorem signed_power (P : Spectrum ι M) (s : ℝ) (n : ℤ) (e : Bool) :
    localPower P s (signed n e) ≤ reserve P s n := by
  cases e
  · exact le_add_of_nonneg_right (localPower_nonneg _ _ _)
  exact le_add_of_nonneg_left (localPower_nonneg _ _ _)

theorem stencil_bound (hp : Moment P s) (hs : 0 < s) (h : 1 ≤ b) (hn : b ≤ |(n:ℝ)|) :
    ‖stencil P s n‖ ≤ cap s / b^2 * M := by
  have := cap_pos s
  have := P.nonneg
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ cap s / b^2 * M)).mpr fun i => ?_
  exact coefficient_bound hp hs h (by rw [signed_abs]; exact hn) _ _

#print axioms coefficient_error
#print axioms stencil_bound

end Leak
end Dark
end QuantumLearning.Stationary
