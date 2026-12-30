import DustUniformArea

/-!
# Aligning one axis with the compressive direction
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


variable (p : Run)

open scoped Real

def magnitude := ‖shear p.E p.T‖
def axis := Circle.exp ((-shear p.E p.T).arg/2)

def leading (z : ℂ) := z + pull (shear p.E p.T) z
def alignment (z : ℂ) := shear p.E p.T * conj z ^ 2

theorem squared_response (z : ℂ) : ‖p.leading z‖^2 =
    (1+‖shear p.E p.T‖^2)*‖z‖^2 + 2*(p.alignment z).re := by
  have hp : pull (shear p.E p.T) z * conj z = p.alignment z := by
    unfold pull alignment
    ring
  rw [leading,add_mag,hp,pull_norm,mul_pow]
  ring

theorem axis_square : (p.magnitude:ℂ) * (p.axis:ℂ)^2 = -shear p.E p.T := by
  rw [axis,angle_double,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Circle.coe_exp]
  simpa only [magnitude,norm_neg] using Complex.norm_mul_exp_arg_mul_I (-shear p.E p.T)

theorem compression_axis : shear p.E p.T * conj (p.axis:ℂ)^2 = -(p.magnitude:ℂ) := by
  have he : (p.axis:ℂ)*conj (p.axis:ℂ) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Circle.norm_coe,one_pow,Complex.ofReal_one]
  calc
    _ = -((p.magnitude:ℂ)*(p.axis:ℂ)^2)*conj (p.axis:ℂ)^2 := by rw [axis_square,neg_neg]
    _ = -(p.magnitude:ℂ)*((p.axis:ℂ)*conj (p.axis:ℂ))^2 := by ring
    _ = _ := by rw [he,one_pow,mul_one]

theorem radial_projection (θ : ℝ) :
    (p.alignment (ray p.axis θ)).re = -(p.magnitude * Real.cos (2*θ)) := by
  rw [alignment,ray,rotation_apply,map_mul,mul_pow,← mul_assoc,compression_axis,← map_pow,
    angle_double,Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.I_re,
    Complex.I_im,Complex.neg_im,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem radial_square (θ : ℝ) :
    ‖p.leading (ray p.axis θ)‖^2 = 1 + p.magnitude^2 - 2*p.magnitude*Real.cos (2*θ) := by
  rw [squared_response,ray_unit,radial_projection]
  unfold magnitude
  ring
end Run

end QuantumLearning.Receiver.Grain.Uniform

#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.squared_response
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.axis_square
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.compression_axis
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.radial_projection
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.radial_square

