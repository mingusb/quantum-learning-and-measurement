import PhaseUpper

/-!
# A cubic bound on the larger test ellipse
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Metric

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

/-- The focal inequality implies the Cartesian inequality. -/
theorem ellipse_cartesian (z : ℂ)
    (hz : ‖z + 1‖ + ‖z - 1‖ ≤ 2 * Real.sqrt (12/5)) :
    7 * z.re ^ 2 + 12 * z.im ^ 2 ≤ 84 / 5 := by
  have h₁ : ‖z + 1‖ ^ 2 = ‖z‖ ^ 2 + 1 + 2 * z.re := by
    simp [Complex.sq_norm, Complex.normSq_add]
  have h₂ : ‖z - 1‖ ^ 2 = ‖z‖ ^ 2 + 1 - 2 * z.re := by
    simp [Complex.sq_norm, Complex.normSq_sub]
  have hs := pow_le_pow_left₀ (by positivity) hz 2
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hs
  have hp : ‖z + 1‖ * ‖z - 1‖ ≤ 19/5 - ‖z‖ ^ 2 := by linarith
  have hp2 := pow_le_pow_left₀ (by positivity) hp 2
  rw [mul_pow, h₁, h₂] at hp2
  have hh : 12 * ‖z‖ ^ 2 - 5 * z.re ^ 2 ≤ 84/5 := by linarith
  rw [Complex.sq_norm, Complex.normSq_apply] at hh
  linarith

/-- A cubic suffices in place of the conformal map from the ellipse to the disk. -/
def flatten (z : ℂ) : ℂ := z - z ^ 3 / 18

private theorem flatten_sq (z : ℂ) :
    ‖flatten z‖ ^ 2 =
      ‖z‖ ^ 2 * (1 - (z.re ^ 2 - z.im ^ 2) / 9 + (‖z‖ ^ 2) ^ 2 / 324) := by
  rw [show flatten z = z * (1 - z ^ 2 / 18) by unfold flatten; ring,
    norm_mul, mul_pow]
  congr 1
  simp only [Complex.sq_norm, Complex.normSq_apply]
  norm_num [Complex.div_re, Complex.div_im, pow_two]
  ring

/-- An explicit closed disk containing the cubic image of the whole ellipse. -/
theorem flatten_ellipse (z : ℂ) (hz : ‖z + 1‖ + ‖z - 1‖ ≤ 2 * Real.sqrt (12/5)) :
    ‖flatten z‖ ≤ 271/200 := by
  have h := ellipse_cartesian z hz
  have hh : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have ht : ‖z‖ ^ 2 ≤ 12/5 := by linarith [sq_nonneg z.im]
  have hx : 19/5 * ‖z‖ ^ 2 - 168/25 ≤ z.re ^ 2 - z.im ^ 2 := by linarith
  have h₀ := sq_nonneg ‖z‖
  have hc := mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (‖z‖ ^ 2 - 2))
  have hs := sq_nonneg (‖z‖ ^ 2 -
    (1 + 168/225 - (4 + 4 * 12/5) / 324) / (2 * (19/45 - (4 + 12/5) / 324)))
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [flatten_sq]
  linarith only [mul_le_mul_of_nonneg_left hx h₀, hc, hs]

#print axioms ellipse_cartesian
#print axioms flatten_ellipse
end QuantumLearning.Fifth
