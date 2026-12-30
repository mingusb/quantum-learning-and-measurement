import LearnBridgeDarkOutputCosts

/-!
# Gross preparation bound with the first-moment fixed-batch correction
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

def bonus (s δ : ℝ) (J r : ℕ) :=
  if s = 1 ∧ r = 0 then ((J:ℝ)+1)/δ^2 else 0

def gross (B : BinaryDevice) (s δ : ℝ) (J r : ℕ) := basicFee B δ J r + bonus s δ J r

def extra (s δ : ℝ) (r ℓ : ℕ) :=
  if s = 1 ∧ r ≠ 0 then 0 else 1 / dyad ℓ s / δ^2

def premium (s : ℝ) := if s = 1 then 1 else geom |s-1|

theorem bonus_nonneg (s δ : ℝ) (J r : ℕ) : 0 ≤ bonus s δ J r := by
  unfold bonus
  split <;> positivity

theorem extra_nonneg (s δ : ℝ) (r ℓ : ℕ) : 0 ≤ extra s δ r ℓ := by
  have := dyad_pos ℓ s
  unfold extra
  split <;> positivity

theorem premium_pos (s : ℝ) : 0 < premium s := by
  unfold premium
  split
  · exact zero_lt_one
  exact geom_pos (abs_pos.mpr (sub_ne_zero.mpr (by assumption)))

theorem gross_ge (B : BinaryDevice) (s δ : ℝ) (J r : ℕ) :
    basicFee B δ J r ≤ gross B s δ J r := le_add_of_nonneg_right (bonus_nonneg _ _ _ _)

theorem gross_pos (B : BinaryDevice) (s : ℝ) (hδ : 0 < δ) (J r : ℕ) :
    0 < gross B s δ J r := (basicFee_pos B hδ J r).trans_le (gross_ge _ _ _ _ _)

theorem gross_floor (B : BinaryDevice) (s : ℝ) (hδ : 0 < δ) (J r : ℕ) :
    1/δ^2 ≤ gross B s δ J r :=
  (le_add_of_nonneg_left (scanVolume_pos B hδ J r).le).trans (gross_ge _ _ _ _ _)

theorem gross_search (B : BinaryDevice) (r : ℕ) (hd : Cover s δ J) :
    dyad J (1-s) / δ^2 ≤ gross B s δ J r := by
  have hδ := hd.accuracy
  have hb := size_pos J
  have hd' := dyad_pos J s
  refine le_trans ?_ ((le_add_of_nonneg_right
    (by positivity : 0 ≤ 1/δ^2)).trans (gross_ge B s δ J r))
  rw [scanVolume,dyad_sub,dyad_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (startup_lower B hδ (search_size J).le r) hb.le)
  field_simp
  linarith [hd.reach]

theorem extra_split (hs : s ≠ 1) (δ : ℝ) (ℓ r : ℕ) :
    size ℓ * extra s δ r ℓ = dyad ℓ (1-s) / δ^2 := by
  simp [extra,hs,dyad_sub,dyad_one]
  ring

#print axioms gross_search
#print axioms extra_split

end Dark
end QuantumLearning.Stationary
