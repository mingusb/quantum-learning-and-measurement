import LearnBridgeDarkFit

/-!
# Coarse and fine accuracy scales for threshold selection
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

def coarse (δ : ℝ) (J ℓ : ℕ) := δ * (dyad ℓ (1/4) / dyad J (1/4))

def pitch (s δ : ℝ) (J ℓ : ℕ) := max (fine s δ ℓ) (coarse δ J ℓ)

theorem coarse_pos (hδ : 0 < δ) (J ℓ : ℕ) : 0 < coarse δ J ℓ :=
  mul_pos hδ (div_pos (dyad_pos _ _) (dyad_pos _ _))

theorem coarse_le (hδ : 0 < δ) (h : ℓ ≤ J) : coarse δ J ℓ ≤ δ :=
  mul_le_of_le_one_right hδ.le ((div_le_one (dyad_pos _ _)).mpr
    (dyad_mono h (by norm_num)))

theorem pitch_pos (s : ℝ) (hδ : 0 < δ) (J ℓ : ℕ) : 0 < pitch s δ J ℓ :=
  (fine_pos _ hδ _).trans_le (le_max_left _ _)

theorem pitch_le (hs : 0 < s) (hδ : 0 < δ) (h : ℓ ≤ J) : pitch s δ J ℓ ≤ δ :=
  max_le (fine_le hs hδ _) (coarse_le hδ h)

theorem fine_pitch (s δ : ℝ) (J ℓ : ℕ) : fine s δ ℓ ≤ pitch s δ J ℓ := le_max_left _ _

theorem coarse_pitch (s δ : ℝ) (J ℓ : ℕ) : coarse δ J ℓ ≤ pitch s δ J ℓ := le_max_right _ _

def fraction (t u : ℝ) := min 1 (u/t)

theorem fraction_nonneg (ht : 0 < t) (hu : 0 ≤ u) : 0 ≤ fraction t u :=
  le_min zero_le_one (div_nonneg hu ht.le)

theorem fraction_le (t u : ℝ) : fraction t u ≤ 1 := min_le_left _ _

theorem fraction_small (ht : 0 < t) (h : u ≤ t) : fraction t u = u/t :=
  min_eq_right ((div_le_one ht).mpr h)

theorem fraction_large (ht : 0 < t) (h : t ≤ u) : fraction t u = 1 :=
  min_eq_left ((one_le_div ht).mpr h)

theorem fraction_cost (ht : 0 < t) (p : ℕ) :
    t^(p+1) * fraction t u ≤ t^p * u := by
  refine (mul_le_mul_of_nonneg_left (min_le_right 1 (u/t)) (pow_nonneg ht.le _)).trans_eq ?_
  rw [pow_succ,mul_assoc,mul_div_cancel₀ _ ht.ne']

theorem coarse_power (δ : ℝ) (J ℓ p : ℕ) :
    coarse δ J ℓ ^ p = δ^p * (dyad ℓ (p/4) / dyad J (p/4)) := by
  rw [coarse,mul_pow,div_pow,dyad_pow,dyad_pow]
  ring_nf

theorem coarse_cost (hd : Cover s δ J) (ℓ p : ℕ) :
    coarse δ J ℓ ^ p / dyad ℓ s ≤
      δ^(p+1) * (dyad ℓ (p/4-s) / dyad J (p/4-s)) := by
  have ha := dyad_pos ℓ s
  have hb := dyad_pos J s
  have hc := dyad_pos ℓ (p/4)
  have hq := dyad_pos J (p/4)
  have hδ := hd.accuracy
  rw [coarse_power,dyad_sub,dyad_sub,pow_succ]
  field_simp
  exact hd.reach

#print axioms coarse_power
#print axioms coarse_cost

end Dark
end QuantumLearning.Stationary
