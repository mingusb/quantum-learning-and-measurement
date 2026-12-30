import LearnBridgeDarkExtrapolate
import LearnBridgeBandCutoff

/-!
# Two design scales with no upper restriction on the moment exponent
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

structure Cover (s δ : ℝ) (J : ℕ) : Prop where
  positive : 0 < s
  accuracy : 0 < δ
  small : δ ≤ 1
  reach : 1 ≤ δ * dyad J s
  first : ∀ j < J, δ * dyad j s < 1

theorem cover_exists (hs : 0 < s) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ J, Cover s δ J := by
  have he : ∃ j, 1 ≤ δ * dyad j s := by
    obtain ⟨j,hj⟩ := exists_nat_gt (extent s δ)
    refine ⟨j,(extent_reach hs hd).mp (hj.le.trans ?_)⟩
    unfold size
    exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
  exact ⟨Nat.find he,hs,hd,hd',Nat.find_spec he,
    fun _ hj => lt_of_not_ge (Nat.find_min he hj)⟩

theorem Cover.extent_le (hd : Cover s δ J) : extent s δ ≤ size J :=
  (extent_reach hd.positive hd.accuracy).mpr hd.reach

theorem Cover.max_size (hd : Cover s δ J) : size J ≤ 2 * extent s δ := by
  have hs := hd.positive
  have h := hd.accuracy
  cases J with
  | zero =>
    rw [size_zero]
    have h₁ : 1 ≤ extent s δ := by
      rw [extent,Real.rpow_neg h.le,← Real.inv_rpow h.le]
      exact Real.one_le_rpow (one_le_inv₀ h |>.mpr hd.small) (by positivity)
    linarith
  | succ j =>
    have hh : size j < extent s δ :=
      lt_of_not_ge (fun hu => (hd.first j (Nat.lt_succ_self _)).not_ge
        ((extent_reach hs h).mp hu))
    rw [size_succ]
    linarith

theorem Cover.tail (hd : Cover s δ J) : 1 / dyad J s ≤ δ :=
  (div_le_iff₀ (dyad_pos _ _)).mpr hd.reach

theorem Cover.ceil (hd : Cover s δ J) : δ * dyad J s ≤ (2:ℝ)^s := by
  have hs := hd.positive
  cases J with
  | zero =>
    rw [dyad_zero,mul_one]
    exact hd.small.trans (Real.one_le_rpow (by norm_num) hs.le)
  | succ j =>
    have h := hd.first j (Nat.lt_succ_self _)
    rw [dyad_mul,← mul_assoc]
    rw [show dyad 1 s = (2:ℝ)^s by simp [dyad,size]]
    exact mul_le_of_le_one_left (by positivity) h.le

structure Layout (s δ : ℝ) (K J : ℕ) : Prop where
  frame : Cover s δ J
  dense : Cover (s+1/2) δ K
  tiles : 2*⌊s⌋₊ ≤ 2^K
  positive : K ≠ 0

theorem Layout.le (hd : Layout s δ K J) : K ≤ J := by
  by_contra! h
  exact (hd.dense.first J h).not_ge
    (hd.frame.reach.trans (mul_le_mul_of_nonneg_left
      (dyad_exp J (by linarith : s ≤ s+1/2)) hd.frame.accuracy.le))

#print axioms cover_exists
#print axioms Layout.le

end Dark
end QuantumLearning.Stationary
