import DustUniformWedge
import DustUniformFrame

/-!
# The exact area change for a constant tide in an arbitrary orientation
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


variable (p : Run)

theorem oriented (c : ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ pull c z = ‖c‖ • z ∧
      pull c (Complex.I*z) = (-‖c‖) • (Complex.I*z) := by
  let z : ℂ := Circle.exp (c.arg/2)
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  have hs : (‖c‖:ℂ)*z^2 = c := by
    rw [show z = (Circle.exp (c.arg/2):ℂ) from rfl,angle_double,
      mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Circle.coe_exp]
    exact Complex.norm_mul_exp_arg_mul_I c
  have hv : z*conj z = 1 := by
    rw [mul_comm,Complex.conj_mul',hz,Complex.ofReal_one,one_pow]
  have hi : pull c z = ‖c‖ • z := by
    rw [pull,Complex.real_smul]
    calc
      _ = (‖c‖:ℂ)*z^2*conj z := by rw [hs]
      _ = (‖c‖:ℂ)*z*(z*conj z) := by ring
      _ = _ := by rw [hv,mul_one]
  refine ⟨z,hz,hi,?_⟩
  rw [pull,map_mul,Complex.conj_I]
  rw [pull,Complex.real_smul] at hi
  rw [Complex.real_smul,Complex.ofReal_neg]
  linear_combination -Complex.I * hi

theorem constant_tide {c : ℂ} (h : ∀ t ∈ Icc 0 p.T, p.E t = c) :
    p.detJ = Real.cos (Real.sqrt ‖c‖*p.T) * Real.cosh (Real.sqrt ‖c‖*p.T) := by
  obtain ⟨z,hz,ha,hb⟩ := oriented c
  have hv := p.wedge_transform z (Complex.I*z)
  have hu : wedge z (Complex.I*z) = 1 := by simpa using wedge_axes hz 1 1
  rw [hu,mul_one,p.growing (k := Real.sqrt ‖c‖) (fun t ht => by
    rw [h t ht,ha,Real.sq_sqrt (norm_nonneg _)]),
    p.shrinking (k := Real.sqrt ‖c‖) (fun t ht => by
      rw [h t ht,hb,Real.sq_sqrt (norm_nonneg _)]),wedge_axes hz] at hv
  exact hv.symm.trans (mul_comm _ _)

end Run

end QuantumLearning.Receiver.Grain.Uniform

#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.oriented
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.constant_tide

