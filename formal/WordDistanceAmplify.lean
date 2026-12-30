import WordDistanceClassical
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# One hundred thirty-nine fresh measurements per adaptive choice
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000


theorem half_power : ((199:ℝ)/200)^139 ≤ 1/2 := by norm_num

theorem amplify_small {y : ℝ} (hy : y ∈ Icc (0:ℝ) (1/2)) :
    (1-y/100)^139 ≤ 1-y := by
  have h := (convexOn_pow (𝕜 := ℝ) 139).2
    (show (1:ℝ) ∈ Ici 0 from by simp)
    (show (199:ℝ)/200 ∈ Ici 0 from by norm_num)
    (show 0 ≤ 1-2*y by linarith only [hy.2])
    (show 0 ≤ 2*y by linarith only [hy.1]) (by ring)
  simp only [smul_eq_mul,mul_one,one_pow] at h
  rw [show 1-2*y+2*y*(199/200)=1-y/100 by ring] at h
  exact h.trans (by linarith only [mul_le_mul_of_nonneg_left half_power (show 0 ≤ 2*y by linarith only [hy.1])])

theorem amplify {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hb : y ≤ 100*x) : (1-x)^139 ≤ max (1-y) (1/2) := by
  rcases le_total y (1/2) with h | h
  · apply le_max_of_le_left
    exact (pow_le_pow_left₀ (sub_nonneg.mpr hx.2)
      (show 1-x ≤ 1-y/100 by linarith only [hb]) _).trans (amplify_small ⟨hy.1,h⟩)
  · apply le_max_of_le_right
    exact (pow_le_pow_left₀ (sub_nonneg.mpr hx.2)
      (show 1-x ≤ 199/200 by linarith only [hb,h]) _).trans half_power

end QuantumLearning.WordDistance

#print axioms QuantumLearning.WordDistance.half_power
#print axioms QuantumLearning.WordDistance.amplify_small
#print axioms QuantumLearning.WordDistance.amplify

