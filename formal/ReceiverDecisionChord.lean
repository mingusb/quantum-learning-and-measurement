import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Angular distance from chord distance on the unit sphere
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


open InnerProductGeometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {x y : H}

theorem tangent {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ π/2) :
    a * Real.cos a ≤ Real.sin a := by
  rcases hb.eq_or_lt with rfl|hl
  · rw [Real.cos_pi_div_two,Real.sin_pi_div_two,mul_zero]
    norm_num
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hl⟩
  rw [← le_div_iff₀ hc,← Real.tan_eq_sin_div_cos]
  exact Real.le_tan ha hl

theorem cos_eq (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Real.cos (angle x y) = 1 - ‖x-y‖^2/2 := by
  rw [norm_sub_sq_real,cos_angle,hx,hy]
  ring

theorem half_chord (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    2*Real.sin (angle x y/2) = ‖x-y‖ := by
  have hn := angle_nonneg x y
  have hl := angle_le_pi x y
  have hp := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ angle x y/2 by linarith) (by linarith)
  have hb := Real.cos_two_mul' (angle x y/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cos_eq hx hy] at hb
  apply (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp
  linarith only [hb,Real.sin_sq_add_cos_sq (angle x y/2)]

theorem angle_chord (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y ≤ ‖x-y‖ + π/2 * ‖x-y‖^2 := by
  have hn := angle_nonneg x y
  have hl := angle_le_pi x y
  have hp : 0 ≤ angle x y/2 := by positivity
  have ha := mul_le_mul_of_nonneg_left
    (Real.cos_le_cos_of_nonneg_of_le_pi hp hl (by linarith)) hn
  rw [cos_eq hx hy] at ha
  have ht := tangent hp (by linarith)
  linarith only [ha,ht,half_chord hx hy,mul_le_mul_of_nonneg_right hl (sq_nonneg ‖x-y‖)]

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.tangent
#print axioms QuantumLearning.Receiver.Decision.cos_eq
#print axioms QuantumLearning.Receiver.Decision.half_chord
#print axioms QuantumLearning.Receiver.Decision.angle_chord

