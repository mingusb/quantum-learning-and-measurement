import LearnBridgeDarkCount

/-!
# The per-band price of the sparse search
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

def edge (J ℓ : ℕ) := dyad ℓ (1/4) / dyad J (1/4)

theorem edge_pos (J ℓ : ℕ) : 0 < edge J ℓ := div_pos (dyad_pos _ _) (dyad_pos _ _)

theorem edge_sum (J : ℕ) : ∑ ℓ ∈ range (J+1), edge J ℓ ≤ geom (1/4) :=
  geom_reverse J (by norm_num)

def scanFactor (ι : Type) [Fintype ι] (M s : ℝ) :=
  4 + absorption (tiltPower s) * (4 + bandFactor ι M s)

theorem scanFactor_pos (ι : Type) [Fintype ι] (hm : 0 ≤ M) (hs : 0 < s) :
    0 < scanFactor ι M s := by
  have := bandFactor_nonneg ι hm s
  have := absorption_pos (tiltPower_pos hs)
  unfold scanFactor
  positivity

theorem count_cost (hp : Moment P s) (hd : Cover s δ J) (ha : Active s K ℓ)
    (hl : ℓ ≤ J) :
    (shell ℓ).card + ceiling (2*size J)^2 * retained P s δ J ℓ ≤
      scanFactor ι M s * (size ℓ * zoom J ℓ ^ ((1:ℝ)/4)) := by
  have hs := hd.positive
  have ht := tiltPower_pos hs
  have hb := size_pos ℓ
  have hc := bandFactor_nonneg ι P.nonneg s
  have hh := absorption_pos ht
  rw [scanFactor,add_mul]
  refine add_le_add ((shell_card ℓ).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right hb.le (Real.one_le_rpow (zoom_ge hl) (by norm_num))) (by norm_num))) ?_
  have he := mul_le_mul (load_power J ht) (retained_min hp hd ha)
    (retained_nonneg _ _ hd.accuracy _ _) (mul_pos hh (dyad_pos _ _)).le
  refine he.trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (interpolate_count hs J ℓ) (by positivity)

def scanVolume (B : BinaryDevice) (δ : ℝ) (J r : ℕ) :=
  size J * startup B δ (2*size J) r

theorem search_size (J : ℕ) : 1 < 2 * size J := by linarith [size_one J]

theorem scanVolume_pos (B : BinaryDevice) (hδ : 0 < δ) (J r : ℕ) :
    0 < scanVolume B δ J r :=
  mul_pos (size_pos _) (startup_pos B hδ (search_size J).le r)

theorem startup_count (B : BinaryDevice) (r : ℕ) (hp : Moment P s) (hd : Cover s δ J)
    (ha : Active s K ℓ) (hl : ℓ ≤ J) :
    startup B (pitch s δ J ℓ) (2*size J) r *
      ((shell ℓ).card + ceiling (2*size J)^2 * retained P s δ J ℓ) ≤
      2 * scanFactor ι M s * (scanVolume B δ J r * edge J ℓ) := by
  have hz := zoom_pos J ℓ
  have hx := (search_size J).le
  have hf := retained_nonneg P s hd.accuracy J ℓ
  have hu := startup_pos B hd.accuracy hx r
  refine (mul_le_mul (pitch_start B r hx hd hl) (count_cost hp hd ha hl)
    (by positivity) (by positivity)).trans_eq ?_
  have he : zoom J ℓ ^ ((1:ℝ)/2) * zoom J ℓ ^ ((1:ℝ)/4) * size ℓ =
      size J * edge J ℓ := by
    rw [← Real.rpow_add hz,mul_comm,zoom_reverse]
    unfold edge
    norm_num
  rw [scanVolume]
  linear_combination 2 * scanFactor ι M s * startup B δ (2*size J) r * he

#print axioms count_cost
#print axioms startup_count

end Dark
end QuantumLearning.Stationary
