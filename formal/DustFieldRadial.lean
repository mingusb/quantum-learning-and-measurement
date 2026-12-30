import DustFieldMotion
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Time derivatives of the inverse cube of distance
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000


def inverseCube (q : ℝ → ℝ) (t : ℝ) := 1/(Real.sqrt (q t))^3
def inverseRate (q g : ℝ → ℝ) (t : ℝ) := -3*g t/(Real.sqrt (q t))^5
def inverseCurvature (q g k : ℝ → ℝ) (t : ℝ) :=
  15*(g t)^2/(Real.sqrt (q t))^7 - 3*k t/(Real.sqrt (q t))^5

variable {q g k : ℝ → ℝ} {t : ℝ}

theorem rate_cube (h : HasDerivAt q (2*g t) t) (hp : 0 < q t) :
    HasDerivAt (inverseCube q) (inverseRate q g t) t := by
  have hx := Real.sqrt_pos.mpr hp
  have hy := (h.sqrt hp.ne').fun_pow 3
  convert (hasDerivAt_const t (1:ℝ)).fun_div hy (pow_pos hx 3).ne' using 1
  · rfl
  · unfold inverseRate
    norm_num
    field_simp

theorem curve_cube (h : HasDerivAt q (2*g t) t) (hg : HasDerivAt g (k t) t)
    (hp : 0 < q t) :
    HasDerivAt (inverseRate q g) (inverseCurvature q g k t) t := by
  have hx := Real.sqrt_pos.mpr hp
  have hy := (h.sqrt hp.ne').fun_pow 5
  convert (hg.const_mul (-3:ℝ)).fun_div hy (pow_pos hx 5).ne' using 1
  · rfl
  · unfold inverseCurvature
    norm_num
    field_simp
    ring

end QuantumLearning.Receiver.Grain.Field

#print axioms QuantumLearning.Receiver.Grain.Field.rate_cube
#print axioms QuantumLearning.Receiver.Grain.Field.curve_cube

