import LearnBridgeDarkAdaptive

/-!
# Predetermined reporting under a known variance budget plus a sparse remainder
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

variable [Nonempty ι]

def fixedScale (t δ z : ℝ) := 2 * max t (δ*√z)

theorem fixedScale_ge (ht : 0 < t) (δ z : ℝ) : t ≤ fixedScale t δ z := by
  unfold fixedScale
  linarith [le_max_left t (δ*√z)]

theorem fixedScale_sq (ht : 0 < t) (hδ : 0 < δ) (hu : 0 ≤ u) :
    t^2 + δ^2*u ≤ fixedScale t δ u ^ 2 := by
  have h₂ := pow_le_pow_left₀ ht.le (le_max_left t (δ*√u)) 2
  have h₃ := pow_le_pow_left₀ (by positivity) (le_max_right t (δ*√u)) 2
  rw [mul_pow,Real.sq_sqrt hu] at h₃
  unfold fixedScale
  nlinarith

theorem fixedScale_pow (ht : 0 < t) (hδ : 0 < δ) (hu : 0 ≤ u) (j : ℕ) :
    fixedScale t δ u ^ (2*j) ≤ 2^(2*j) * (t^(2*j)+δ^(2*j)*u^j) := by
  rw [fixedScale,mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total t (δ*√u) with h | h
  · rw [max_eq_right h,mul_pow,pow_mul (√u),Real.sq_sqrt hu]
    exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left h]
  exact le_add_of_nonneg_right (by positivity)

def fixedFactor (T : Tuning M G) (ι : Type) [Fintype ι] (j : ℕ) :=
  factor T ι j * 2^j

theorem fixedFactor_pos (T : Tuning M G) (ι : Type) [Fintype ι] [Nonempty ι] (j : ℕ) :
    0 < fixedFactor T ι j := mul_pos (factor_pos T ι j) (by positivity)

theorem fixed_moment (T : Tuning M G) (j : ℕ) (ht : 0 < t) (hδ : 0 < δ) (hu : 0 ≤ u)
    (hk : 1 ≤ k*B.κ*t)
    (hv : B.ρ+P.both n ≤ k*B.κ*t^2 + k*B.κ*δ^2*u) :
    (observe B T P n k).avg (fun y => near (recover B T y) (target P n)^(2*j)) ≤
      fixedFactor T ι (2*j) * (t^(2*j)+δ^(2*j)*u^j) := by
  have hs := fixedScale_ge ht δ u
  have hκ := B.contrast
  have hk' : 0 < k := by
    rcases k.eq_zero_or_pos with he | he
    · norm_num [he] at hk
    exact he
  have h₀ := hk.trans (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ k*B.κ))
  have h₁ := mul_le_mul_of_nonneg_left (fixedScale_sq ht hδ hu)
    (by positivity : 0 ≤ k*B.κ)
  rw [mul_add,← mul_assoc _ (δ^2)] at h₁
  refine (moments T (2*j) hk' (ht.trans_le hs) h₀ (hv.trans h₁)).trans ?_
  rw [fixedFactor,mul_assoc]
  exact mul_le_mul_of_nonneg_left (fixedScale_pow ht hδ hu j) (factor_pos _ _ _).le

#print axioms fixed_moment

end Dark
end QuantumLearning.Stationary
