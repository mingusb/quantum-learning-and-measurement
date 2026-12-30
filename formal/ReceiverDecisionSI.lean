import ReceiverDecisionDistance
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The action scale for equal masses and a one-diameter separation in SI units
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


def diameter : ℝ := 15/10^7
def density : ℝ := 2000
def mass : ℝ := density * (4/3) * π * (diameter/2)^3
def inertia : ℝ := mass/2 * diameter^2
def planck : ℝ := 662607015/10^42
def reduced : ℝ := planck/(2*π)
def unitAction : ℝ := inertia/(2*reduced) * (500/6) * (1/10^70)

theorem moments :
    inertia = density*π*diameter^5/12 ∧ 39760782021/10^37 < inertia ∧
      inertia < 39760782023/10^37 := by
  unfold inertia mass diameter density
  refine ⟨by ring,?_,?_⟩
  · linarith only [Real.pi_gt_d20]
  · linarith only [Real.pi_lt_d20]

theorem scale_formula : unitAction =
    π^2 * ((2000:ℝ)/12*(15/10^7)^5 * (10^42/662607015) * (500/6) * (1/10^70)) := by
  unfold unitAction reduced planck
  rw [moments.1]
  unfold density diameter
  rw [← mul_div_assoc 2 (662607015/10^42:ℝ) (2*π),div_div_eq_mul_div]
  ring

theorem unit_bounds :
    1570968636933904618/10^79 < unitAction ∧ unitAction < 1570968636933904620/10^79 := by
  rw [scale_formula]
  have ha := pow_lt_pow_left₀ Real.pi_gt_d20 (by norm_num) (by decide : (2:ℕ) ≠ 0)
  have hb := pow_lt_pow_left₀ Real.pi_lt_d20 Real.pi_pos.le (by decide : (2:ℕ) ≠ 0)
  exact ⟨by linarith only [ha],by linarith only [hb]⟩

theorem unit_pos : 0 < unitAction := lt_trans (by norm_num) unit_bounds.1

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.moments
#print axioms QuantumLearning.Receiver.Decision.scale_formula
#print axioms QuantumLearning.Receiver.Decision.unit_bounds
#print axioms QuantumLearning.Receiver.Decision.unit_pos

