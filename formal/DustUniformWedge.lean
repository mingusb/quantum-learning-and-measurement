import DustUniformStretch
import DustUniformDet

/-!
# The determinant can be computed in any orthonormal pair of axes
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


variable (p : Run)

theorem decompose (z : ℂ) : p.endpoint z =
    z.re • p.endpoint 1 + z.im • p.endpoint Complex.I := by
  have h : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    simpa only [Complex.real_smul,mul_one] using Complex.re_add_im z
  have e := congrArg p.transport h
  rw [map_add,map_smul,map_smul] at e
  exact e.symm

theorem wedge_transform (z w : ℂ) :
    wedge (p.endpoint z) (p.endpoint w) = p.detJ * wedge z w := by
  rw [p.decompose z,p.decompose w,p.jacobian]
  simp only [wedge,Complex.real_smul,Complex.mul_im,Complex.mul_re,Complex.conj_im,
    Complex.conj_re,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem wedge_axes {z : ℂ} (hz : ‖z‖ = 1) (a b : ℝ) :
    wedge (a • z) (b • (Complex.I*z)) = a*b := by
  have h : conj z*z = 1 := by rw [Complex.conj_mul',hz,Complex.ofReal_one,one_pow]
  have e : conj (a • z)*(b • (Complex.I*z)) = (a:ℂ)*b*Complex.I := by
    simp only [Complex.real_smul,map_mul,Complex.conj_ofReal]
    calc
      _ = (a:ℂ)*b*Complex.I*(conj z*z) := by ring
      _ = _ := by rw [h,mul_one]
  rw [wedge,e]
  simp

end Run

end QuantumLearning.Receiver.Grain.Uniform

#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.decompose
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.wedge_transform
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.wedge_axes

