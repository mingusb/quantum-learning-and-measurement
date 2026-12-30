import LearnBridgeDarkBasis

/-!
# Uniform extrapolation of the signed polynomial using the same physical controls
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

variable {z : Fin l → ℤ} {H : ℝ}

theorem transfer_bound (hz : Nodes z n b) (hn : b ≤ |(n:ℝ)|) (i : Fin l) :
    |transfer z i n| ≤ 4 * baseCost l * (b/|(n:ℝ)|)^2 := by
  have hb := zero_lt_one.trans_le hz.band
  have h := hb.trans_le hn
  have hn' := abs_pos.mp h
  have hi := hz.positive i
  have hr : |inverse n / inverse (z i)| = (z i:ℝ)/|(n:ℝ)| := by
    rw [inverse,inverse,abs_div,abs_div,abs_div,abs_one,abs_mul,abs_mul,abs_of_pos hi,
      abs_of_pos Real.pi_pos]
    field_simp
  rw [transfer,abs_mul,← div_pow,abs_pow,hr]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (hz.upper i) h.le) 2) (basis_bound hz hn i)
      (by positivity) (by positivity)).trans_eq ?_
  ring

theorem coefficient_transfer (hp : Moment P s) (hs : 0 < s) (hz : Nodes z n b)
    (hl : l = ⌊s⌋₊) (e : Bool) (i j : ι) :
    coefficient P s (signed n e) i j =
      ∑ a, (transfer z a n : ℂ) * coefficient P s (signed (z a) e) i j := by
  rw [coefficient,filter_transfer P hz hl,integral_finsetSum]
  · simp only [integral_const_mul,coefficient]
  intro a _
  refine (filter_int hp hs ?_ i j).const_mul _
  rw [signed_abs,abs_of_pos (hz.positive a)]
  exact hz.band.trans (hz.lower a)

theorem stencil_transfer (hp : Moment P s) (hs : 0 < s) (hz : Nodes z n b)
    (hl : l = ⌊s⌋₊) :
    stencil P s n = ∑ i, (transfer z i n : ℂ) • stencil P s (z i) := by
  funext a
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,stencil]
  rw [coefficient_transfer hp hs hz hl]

theorem near_transfer (hp : Moment P s) (hq : Moment Q s) (hs : 0 < s)
    (hz : Nodes z n b) (hn : b ≤ |(n:ℝ)|) (hl : l = ⌊s⌋₊) :
    near (stencil P s n) (stencil Q s n) ≤
      4 * baseCost l * (b/|(n:ℝ)|)^2 *
        ∑ i, near (stencil P s (z i)) (stencil Q s (z i)) := by
  rw [stencil_transfer hp hs hz hl,stencil_transfer hq hs hz hl]
  simp only [near,radius,← sum_sub_distrib,← smul_sub,← mul_sum]
  rw [mul_left_comm,mul_sum]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_)
    (by unfold traceFactor; positivity)
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (transfer_bound hz hn i) (norm_nonneg _)

#print axioms stencil_transfer
#print axioms near_transfer

end Leak
end Dark
end QuantumLearning.Stationary
