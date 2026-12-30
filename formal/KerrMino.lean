import KerrInward
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The radial quadrature for Mino time
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open MeasureTheory

def minoRate (u : Momentum) (x : ℝ) := 1 / Real.sqrt (factor u x)
def mino (u : Momentum) := primitive (minoRate u)

variable {u : Momentum} {x : ℝ}

theorem radius_pos (h : x ∈ chart) : 0 < radius x :=
  lt_trans (by norm_num) (chart_bounds h).1

theorem radius_cont : Continuous radius := continuous_const.sub continuous_id'

theorem factor_pos (p : Drop u) (h : x ∈ chart) : 0 < factor u x := by
  have hr := radius_pos h
  exact lt_of_lt_of_le (by positivity) (uniform_margin p (chart_bounds h))

theorem factor_cont (u : Momentum) : Continuous (factor u) := by
  unfold factor radial radius
  fun_prop

theorem mino_reg (p : Drop u) : Regular chart (minoRate u) := by
  refine ⟨chart_domain,continuousOn_const.div (factor_cont u).sqrt.continuousOn ?_,?_⟩
  · exact fun _ hx => (Real.sqrt_pos.mpr (factor_pos p hx)).ne'
  · exact fun _ hx => one_div_pos.mpr (Real.sqrt_pos.mpr (factor_pos p hx))

theorem mino_max (p : Drop u) (h : x ∈ chart) :
    minoRate u x ≤ 0.9 / (radius x * Real.sqrt (radius x)) := by
  have hr := radius_pos h
  have hf := factor_pos p h
  have hsq : (radius x * Real.sqrt (radius x))^2 ≤ (0.9 * Real.sqrt (factor u x))^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hr.le,Real.sq_sqrt hf.le]
    have hm : 4/3*(radius x)^3 ≤ factor u x := uniform_margin p (chart_bounds h)
    linarith only [hm,show 0 < radius x^3 by positivity]
  unfold minoRate
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact le_of_sq_le_sq hsq (by positivity)

theorem upper_primitive (h : x ∈ chart) :
    HasDerivAt (fun y => 1.8 / Real.sqrt (radius y))
      (0.9 / (radius x * Real.sqrt (radius x))) x := by
  have hr := radius_pos h
  have hd : HasDerivAt radius (-1) x := by
    simpa only using! ((hasDerivAt_id' x).const_sub start)
  have hg := (hasDerivAt_const x (1.8:ℝ)).div (hd.sqrt hr.ne') (Real.sqrt_pos.mpr hr).ne'
  convert hg using 1
  rw [Real.sq_sqrt hr.le]
  field_simp
  ring

end QuantumLearning.Tidal.Flow

#print axioms QuantumLearning.Tidal.Flow.radius_pos
#print axioms QuantumLearning.Tidal.Flow.radius_cont
#print axioms QuantumLearning.Tidal.Flow.factor_pos
#print axioms QuantumLearning.Tidal.Flow.factor_cont
#print axioms QuantumLearning.Tidal.Flow.mino_reg
#print axioms QuantumLearning.Tidal.Flow.mino_max
#print axioms QuantumLearning.Tidal.Flow.upper_primitive

