import LearnBridgeDarkLayout

/-!
# Choice of the lower scale and the common even loss exponent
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

theorem eventually_layout (hs : 0 < s) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ K J, Layout s δ K J := by
  let m := 2*⌊s⌋₊
  have hd := dyad_pos m (s+1/2)
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds zero_lt_one),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity : 0 < 1 / dyad m (s+1/2)))]
    with δ hδ hδ' hsmall
  obtain ⟨J,hJ⟩ := cover_exists hs hδ hδ'
  obtain ⟨K,hK⟩ := cover_exists (by positivity : 0 < s+1/2) hδ hδ'
  have hm : m < K := by
    by_contra! h
    exact ((lt_div_iff₀ hd).mp hsmall).not_ge (hK.reach.trans
      (mul_le_mul_of_nonneg_left (dyad_mono h (by positivity)) hK.accuracy.le))
  exact ⟨K,J,hJ,hK,(hm.trans Nat.lt_two_pow_self).le,(Nat.zero_le m |>.trans_lt hm).ne'⟩

def slope (s : ℝ) := if 1 < s then 1 / (4*s) else s/4

theorem slope_pos (hs : 0 < s) : 0 < slope s := by unfold slope; split <;> positivity

theorem slope_le (hs : 0 < s) : slope s ≤ 1/4 := by
  unfold slope
  split
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

theorem slope_order (hs : 0 < s) : 4*slope s ≤ order s := by
  have hu := slope_le hs
  rcases lt_or_ge 1 s with h | h
  · rw [order,min_eq_right h.le]
    linarith
  rw [order,min_eq_left h,slope,ite_eq_right h.not_gt]
  linarith

theorem slope_product (hs : 0 < s) : slope s * s ≤ 1/4 := by
  rcases lt_or_ge 1 s with h | h
  · rw [slope,ite_eq_left h]
    exact le_of_eq (by field_simp)
  exact (mul_le_of_le_one_right (slope_pos hs).le h).trans (slope_le hs)

structure Exponent (s : ℝ) (p : ℕ) : Prop where
  positive : 0 < s
  lower : 2 ≤ (p:ℝ)*slope s

theorem exponent_exists (hs : 0 < s) : ∃ j : ℕ, Exponent s (2*j) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (1 / slope s)
  refine ⟨j,hs,?_⟩
  push_cast
  linarith [(div_lt_iff₀ (slope_pos hs)).mp hj]

theorem Exponent.four (he : Exponent s p₀) : 4 ≤ p₀ := by
  have : (4:ℝ) ≤ p₀ := by
    linarith [he.lower,mul_le_mul_of_nonneg_left (slope_le he.positive)
      (Nat.cast_nonneg (α := ℝ) p₀)]
  exact_mod_cast this

theorem Exponent.large (he : Exponent s p₀) : 0 < ((p₀:ℝ)-1)/4-s := by
  have h := mul_le_mul_of_nonneg_left (slope_product he.positive)
    (Nat.cast_nonneg (α := ℝ) p₀)
  have h' : (4:ℝ) ≤ p₀ := by exact_mod_cast he.four
  linarith [mul_le_mul_of_nonneg_right he.lower he.positive.le]

#print axioms eventually_layout
#print axioms exponent_exists
#print axioms Exponent.large

end Dark
end QuantumLearning.Stationary
