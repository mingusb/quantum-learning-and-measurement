import LearnBridgeDarkLog

/-!
# Residual count and interpolation of the two elementary count bounds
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

variable {K N p₀ : ℕ} {η : ℝ}

variable {F : ℤ → Feature ι}

variable {H : ℤ → Feature ι}

variable {a₀ m₀ i₀ : ℕ}

def retained (P : Spectrum ι M) (s δ : ℝ) (J ℓ : ℕ) :=
  ∑ n ∈ shell ℓ, fraction (pitch s δ J ℓ) (residual P s n)

theorem retained_nonneg (P : Spectrum ι M) (s : ℝ) (hδ : 0 < δ) (J ℓ : ℕ) :
    0 ≤ retained P s δ J ℓ :=
  sum_nonneg fun _ _ => fraction_nonneg (pitch_pos s hδ J ℓ) (residual_nonneg _ _ _)

theorem retained_card (P : Spectrum ι M) (s δ : ℝ) (J ℓ : ℕ) :
    retained P s δ J ℓ ≤ 4 * size ℓ := by
  unfold retained
  refine le_trans (sum_le_sum (fun _ _ => fraction_le _ _)) ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact shell_card ℓ

theorem retained_mass (hp : Moment P s) (hd : Cover s δ J) (ha : Active s K ℓ) :
    retained P s δ J ℓ ≤ bandFactor ι M s * zoom J ℓ ^ (s+1/4) := by
  have hc := bandFactor_nonneg ι P.nonneg s
  have hδ := hd.accuracy
  have h₁ := dyad_pos ℓ s
  have h₂ := dyad_pos J s
  have h₃ := coarse_pos hδ J ℓ
  have hz := zoom_pos J ℓ
  unfold retained
  refine le_trans (sum_le_sum (fun _ _ => min_le_right _ _)) ?_
  rw [← sum_div]
  refine (div_le_div_of_nonneg_right (residual_band hp hd.positive ha) (pitch_pos s hδ J ℓ).le).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ bandFactor ι M s / dyad ℓ s)
    h₃ (coarse_pitch _ _ _ _)).trans ?_
  rw [Real.rpow_add hz,← coarse_ratio hδ,zoom_power]
  field_simp
  linarith [mul_le_mul_of_nonneg_left hd.reach hc]

theorem retained_min (hp : Moment P s) (hd : Cover s δ J) (ha : Active s K ℓ) :
    retained P s δ J ℓ ≤ (4 + bandFactor ι M s) *
      min (size ℓ) (zoom J ℓ ^ (s+1/4)) := by
  have hc := bandFactor_nonneg ι P.nonneg s
  have hz := zoom_pos J ℓ
  have hh := size_pos ℓ
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact le_min
    ((retained_card P s δ J ℓ).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hc) hh.le))
    ((retained_mass hp hd ha).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)))

theorem interpolate_count (hs : 0 < s) (J ℓ : ℕ) :
    dyad J (tiltPower s) * min (size ℓ) (zoom J ℓ ^ (s+1/4)) ≤
      size ℓ * zoom J ℓ ^ ((1:ℝ)/4) := by
  have hz := zoom_pos J ℓ
  have hb := size_pos ℓ
  refine (mul_le_mul_of_nonneg_left (tilted_min hb (by positivity : 0 < zoom J ℓ ^ (s+1/4))
    (tiltPower_pos hs) (tiltPower_le hs)) (dyad_pos _ _).le).trans_eq ?_
  rw [dyad,← zoom_size J ℓ,Real.mul_rpow hb.le hz.le,
    ← Real.rpow_mul hz.le, mul_mul_mul_comm,← Real.rpow_add hb,
    ← Real.rpow_add hz,tiltPower_eq hs,add_sub_cancel,Real.rpow_one]

#print axioms retained_min
#print axioms interpolate_count

end Dark
end QuantumLearning.Stationary
