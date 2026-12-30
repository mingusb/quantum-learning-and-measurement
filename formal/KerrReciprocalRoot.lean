import KerrScattering

/-!
# Rational bounds for the two radial square roots
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Timing

open Set Filter Topology
open MeasureTheory
open scoped Real
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

def amp (y : ℝ) := Real.sqrt (1/(1-y))
def approxRoot (k y : ℝ) := 1 + y/2 + k*y^2
def gap (k y : ℝ) :=
  (3/4-2*k)+(1/4+k)*y+(k-k^2)*y^2+k^2*y^3

theorem gap_identity (k y : ℝ) :
    1 - (1-y)*approxRoot k y^2 = y^2 * gap k y := by
  unfold approxRoot gap
  ring

theorem amp_sq {y : ℝ} (hy : y < 1) : amp y ^ 2 = 1/(1-y) := by
  have h := sub_pos.mpr hy
  exact Real.sq_sqrt (by positivity)

theorem amp_below {y k : ℝ} (hy : y < 1) (hg : 0 ≤ gap k y) :
    approxRoot k y ≤ amp y := by
  have hs : approxRoot k y ^ 2 ≤ amp y ^ 2 := by
    rw [amp_sq hy,le_div_iff₀ (by linarith)]
    linarith only [gap_identity k y,mul_nonneg (sq_nonneg y) hg]
  nlinarith only [hs,show 0 ≤ amp y from Real.sqrt_nonneg _]

theorem amp_above {y k : ℝ} (hy : y < 1) (hg : gap k y ≤ 0)
    (hp : 0 ≤ approxRoot k y) : amp y ≤ approxRoot k y := by
  have hs : amp y ^ 2 ≤ approxRoot k y ^ 2 := by
    rw [amp_sq hy,div_le_iff₀ (by linarith)]
    linarith only [gap_identity k y,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) hg]
  nlinarith only [hs,hp]

theorem scatter_root {y : ℝ} (ha : 0 ≤ y) (hb : y ≤ 1/5) :
    approxRoot (3/8) y ≤ amp y ∧ amp y ≤ approxRoot (1/2) y := by
  have hc : y < 1 := by linarith
  have h₂ : y^2 ≤ (1/5:ℝ)^2 := pow_le_pow_left₀ ha hb _
  have h₃ : y^3 ≤ (1/5:ℝ)^3 := pow_le_pow_left₀ ha hb _
  constructor
  · apply amp_below hc
    unfold gap
    linarith only [ha,sq_nonneg y,pow_nonneg ha 3]
  · apply amp_above hc
    · unfold gap
      linarith only [hb,h₂,h₃]
    · unfold approxRoot
      positivity

theorem infall_root {y : ℝ} (ha : -0.18 ≤ y) (hb : y ≤ 0.005) :
    approxRoot 0.25 y ≤ amp y ∧ amp y ≤ approxRoot 0.4 y := by
  have hc : y < 1 := by linarith
  have h₂ : y^2 ≤ 0.18^2 := by nlinarith
  have h₃ := mul_nonneg (show 0 ≤ y + 0.18 by linarith) (sq_nonneg y)
  have h₄ := mul_nonneg (show 0 ≤ 0.005-y by linarith) (sq_nonneg y)
  constructor
  · apply amp_below hc
    unfold gap
    linarith only [ha,h₃,sq_nonneg y]
  · apply amp_above hc
    · unfold gap
      linarith only [hb,h₂,h₄]
    · unfold approxRoot
      linarith only [ha,sq_nonneg y]

end QuantumLearning.Tidal.Flow.Timing

#print axioms QuantumLearning.Tidal.Flow.Timing.gap_identity
#print axioms QuantumLearning.Tidal.Flow.Timing.amp_sq
#print axioms QuantumLearning.Tidal.Flow.Timing.amp_below
#print axioms QuantumLearning.Tidal.Flow.Timing.amp_above
#print axioms QuantumLearning.Tidal.Flow.Timing.scatter_root
#print axioms QuantumLearning.Tidal.Flow.Timing.infall_root

