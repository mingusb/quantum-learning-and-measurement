import LearnBridgeDarkScanFee

/-!
# Base price for direct reporting and screening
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

def resolution (s δ : ℝ) (K J ℓ : ℕ) :=
  if Active s K ℓ then pitch s δ J ℓ else fine s δ ℓ

theorem resolution_ge (s δ : ℝ) (K J ℓ : ℕ) : fine s δ ℓ ≤ resolution s δ K J ℓ := by
  unfold resolution
  split
  · exact fine_pitch _ _ _ _
  exact le_rfl

theorem resolution_pos (s : ℝ) (hδ : 0 < δ) (K J ℓ : ℕ) :
    0 < resolution s δ K J ℓ :=
  (fine_pos _ hδ _).trans_le (resolution_ge _ _ _ _ _)

theorem resolution_unit (hd : Cover s δ J) (hl : ℓ ≤ J) (K : ℕ) :
    resolution s δ K J ℓ ≤ 1 := by
  rw [resolution]
  split
  · exact (pitch_le hd.positive hd.accuracy hl).trans hd.small
  exact (fine_le hd.positive hd.accuracy _).trans hd.small

theorem dense_fine (hd : Layout s δ K J) (hs : 1 < s) (hl : ℓ ≤ K) :
    size ℓ * (δ/fine s δ ℓ)^2 ≤ 4 * size J * denseEdge K ℓ := by
  have hδ := hd.frame.accuracy
  have hh := dyad_pos ℓ (slope s)
  have hk := size_pos K
  have hb := size_pos ℓ
  have h₁ := hd.dense_width hs
  rw [dyad_add,dyad_one,show 2*slope s = (↑(2:ℕ):ℝ)*slope s by norm_num,← dyad_pow] at h₁
  rw [fine,denseEdge,ite_eq_left hl,div_div_eq_mul_div,mul_div_cancel_left₀ _ hδ.ne']
  have hm := dyad_mono hl (slope_pos hd.frame.positive).le
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hm 2) hb.le).trans ?_
  field_simp
  rwa [mul_comm]

theorem dense_start (B : BinaryDevice) (r : ℕ) (hd : Layout s δ K J)
    (hs : 1 < s) (hl : ℓ ≤ K) :
    startup B (fine s δ ℓ) (2*size J) r * (shell ℓ).card ≤ 32 * tariff B s δ K J r ℓ := by
  have hδ := hd.frame.accuracy
  have ht := fine_pos s hδ ℓ
  have hx := (search_size J).le
  have hh := startup_adjust B ht (fine_le hd.frame.positive hδ _) hx r
  have hu := startup_pos B hδ hx r
  refine (mul_le_mul hh (shell_card ℓ) (by positivity) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tariff_parts B s hδ K J r ℓ).2.1
    (by norm_num : (0:ℝ) ≤ 32))
  rw [scanVolume]
  linarith [mul_le_mul_of_nonneg_right (dense_fine hd hs hl) hu.le]

#print axioms dense_start

end Dark
end QuantumLearning.Stationary
