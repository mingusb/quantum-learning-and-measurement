import LearnBridgeProjVariable

/-!
# First batch with the stated effective count and no trials for small moment order
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {p : ℕ}

def batch (B : BinaryDevice) (s t : ℝ) (ℓ : ℕ) : ℝ :=
  if 1 < s then ⌈1/t + (B.ρ + height s ℓ)/t^2⌉₊ else 0

def trials (B : BinaryDevice) (s t : ℝ) (ℓ : ℕ) :=
  Original.repetitions B (batch B s t ℓ)

theorem no_trials (B : BinaryDevice) (hs : s ≤ 1) (t : ℝ) (ℓ : ℕ) :
    trials B s t ℓ = 0 := by
  simp [trials,batch,not_lt.mpr hs,Original.repetitions]

theorem batch_le (B : BinaryDevice) (ht : 0 < t) (s : ℝ) (ℓ : ℕ) :
    batch B s t ℓ ≤ 1/t + (B.ρ + height s ℓ)/t^2 + 1 := by
  have := B.rho_nonneg
  have := height_nn s ℓ
  unfold batch
  split
  · exact (Nat.ceil_lt_add_one (by positivity)).le
  positivity

structure Enough (B : BinaryDevice) (s t m : ℝ) (ℓ : ℕ) : Prop where
  pos : 0 < m
  inv : 1/t ≤ m
  var : (B.ρ + height s ℓ)/t^2 ≤ m

theorem sufficient (B : BinaryDevice) (ht : 0 < t) (hs : 1 < s) (ℓ : ℕ) :
    Enough B s t (batch B s t ℓ) ℓ := by
  have := B.rho_nonneg
  have := height_nn s ℓ
  have he : 1/t + (B.ρ + height s ℓ)/t^2 ≤ batch B s t ℓ := by
    rw [batch,ite_eq_left hs]
    exact Nat.le_ceil _
  exact ⟨lt_of_lt_of_le (by positivity) he,
    (le_add_of_nonneg_right (by positivity)).trans he,
    (le_add_of_nonneg_left (by positivity)).trans he⟩

def intensity (B : BinaryDevice) (P : Spectrum ι M) (n : ℤ) := B.ρ + P.both n

theorem intensity_nn (B : BinaryDevice) (P : Spectrum ι M) (n : ℤ) :
    0 ≤ intensity B P n := add_nonneg B.rho_nonneg (P.both_nonneg n)

def intensityCost (M : ℝ) := 4 + 32*M

theorem intensityCost_nn (hM : 0 ≤ M) : 0 ≤ intensityCost M := by
  unfold intensityCost
  positivity

theorem total_intensity (B : BinaryDevice) (hp : Moment P s) (hs : 1 < s) (ℓ : ℕ) :
    ∑ i : Index ℓ, intensity B P i.val ≤
      intensityCost M * size ℓ * (B.ρ + height s ℓ) := by
  have hz := size_pos ℓ
  have hm := P.nonneg
  have hρ := B.rho_nonneg
  have hh := trace hp (zero_lt_one.trans hs) ℓ
  rw [Bands.order,min_eq_right hs.le,dyad_one] at hh
  simp only [intensity,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right (card ℓ) hρ) hh).trans ?_
  rw [intensityCost,height,ite_eq_left hs]
  field_simp
  linarith [mul_nonneg (mul_nonneg hm (sq_nonneg (size ℓ))) hρ]

#print axioms no_trials
#print axioms total_intensity

end Project
end Dark
end QuantumLearning.Stationary
