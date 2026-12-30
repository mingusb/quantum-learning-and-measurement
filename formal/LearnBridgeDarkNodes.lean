import LearnBridgeDarkLagrange

/-!
# Common interpolation coefficients for all matrix entries, signs and spectra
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

structure Nodes (z : Fin l → ℤ) (n : ℤ) (b : ℝ) : Prop where
  band : 1 ≤ b
  lower : ∀ i, b ≤ (z i:ℝ)
  upper : ∀ i, (z i:ℝ) ≤ 2*b
  parity : ∀ i, Even (z i - n)
  gap : ∀ i j, i ≠ j → b ≤ 2*l*|(z i:ℝ)-z j|

theorem Nodes.positive (hz : Nodes z n b) (i : Fin l) : 0 < (z i:ℝ) :=
  zero_lt_one.trans_le (hz.band.trans (hz.lower i))

theorem Nodes.nonzero (hz : Nodes z n b) (i : Fin l) : inverse (z i) ≠ 0 := by
  have := hz.positive i
  unfold inverse
  positivity

theorem Nodes.injective (hz : Nodes z n b) : Function.Injective (inverse ∘ z) := by
  intro i j he
  simp only [Function.comp_apply,inverse,one_div,inv_inj] at he
  have hh := mul_left_cancel₀ Real.pi_pos.ne' he
  by_contra h
  have hg := hz.gap i j h
  rw [hh,sub_self,abs_zero,mul_zero] at hg
  linarith [hz.band]

def transfer (z : Fin l → ℤ) (i : Fin l) (n : ℤ) :=
  inverse n ^ 2 / inverse (z i)^2 * basis z i n

theorem smooth_transfer (hz : Nodes z n b) (hl : l = ⌊s⌋₊) (e : Bool) (w : ℝ) :
    smooth s (signed n e) w =
      ∑ i, transfer z i n * smooth s (signed (z i) e) w := by
  simp only [smooth,numerator_signed,inverse_signed,← hl,← mul_assoc w (direction e)]
  rw [partial_interpolate hz.injective,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [numerator_match (hz.parity i),transfer]
  have := hz.nonzero i
  field_simp

theorem filter_transfer (P : Spectrum ι M) (hz : Nodes z n b) (hl : l = ⌊s⌋₊)
    (e : Bool) (i j : ι) :
    filter P s (signed n e) i j =
      fun w => ∑ a, (transfer z a n : ℂ) * filter P s (signed (z a) e) i j w := by
  funext w
  simp only [filter,smooth_transfer hz hl,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_assoc]

#print axioms smooth_transfer
#print axioms filter_transfer

end Leak
end Dark
end QuantumLearning.Stationary
