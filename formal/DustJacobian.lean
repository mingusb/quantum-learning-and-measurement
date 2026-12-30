import DustSecond

/-!
# The second-order area change with a non-asymptotic remainder
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

def wedge (x y : ℂ) := (conj x * y).im

theorem wedge_bound (x y : ℂ) : |wedge x y| ≤ ‖x‖*‖y‖ := by
  apply (Complex.abs_im_le_norm _).trans
  rw [norm_mul,Complex.norm_conj]

theorem wedge_delta (a b c d : ℂ) : |wedge a b - wedge c d| ≤
    ‖a-c‖*‖b‖ + ‖c‖*‖b-d‖ := by
  have he : wedge a b - wedge c d = wedge (a-c) b + wedge c (b-d) := by
    simp only [wedge, map_sub,sub_mul,mul_sub,Complex.sub_im]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (wedge_bound _ _) (wedge_bound _ _))

theorem jacobian : detPlane = wedge (endpoint 1) (endpoint Complex.I) := by
  rw [plane_formula,wedge,Complex.mul_im,Complex.conj_im,Complex.conj_re]
  ring

theorem second_area :
    wedge (secondPoint 1) (secondPoint Complex.I) =
      (1+2*(twice earth finish).re - ‖shear earth finish‖^2)+‖twice earth finish‖^2 := by
  simp only [wedge,secondPoint,pull,Complex.conj_I,map_one,Complex.mul_im,Complex.mul_re,
    Complex.conj_im,Complex.conj_re,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
    Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem endpoint_unit {z : ℂ} (h : ‖z‖ = 1) : ‖endpoint z‖ ≤ 2 := by
  obtain ⟨hh,hx,hv⟩ := motion z
  simpa only [h,mul_one] using! earth_small.separation_bound earth_half hh hx hv
    finish (right_mem_Icc.mpr duration_pos.le)

theorem jacobian_error :
    |detPlane - (1+2*(twice earth finish).re - ‖shear earth finish‖^2)| ≤ 11/10^96 := by
  have hu := second_error 1
  have hv := second_error Complex.I
  rw [norm_one,mul_one] at hu
  rw [Complex.norm_I,mul_one] at hv
  have hl : ‖secondPoint 1‖ ≤ 3 := by
    have hn := abs_le.mp ((abs_norm_sub_norm_le _ _).trans hu)
    linarith only [hn.1,endpoint_unit (norm_one (α := ℂ))]
  have he := wedge_delta (endpoint 1) (endpoint Complex.I) (secondPoint 1) (secondPoint Complex.I)
  have ha := he.trans (add_le_add
    (mul_le_mul hu (endpoint_unit Complex.norm_I) (norm_nonneg _) (by norm_num))
    (mul_le_mul hl hv (norm_nonneg _) (by norm_num)))
  rw [← jacobian,second_area] at ha
  have hb := pow_le_pow_left₀ (norm_nonneg _) twice_bound 2
  rw [abs_le] at ha ⊢
  constructor <;> linarith only [ha.1,ha.2,hb,sq_nonneg ‖twice earth finish‖]

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.wedge_bound
#print axioms QuantumLearning.Receiver.Grain.wedge_delta
#print axioms QuantumLearning.Receiver.Grain.jacobian
#print axioms QuantumLearning.Receiver.Grain.second_area
#print axioms QuantumLearning.Receiver.Grain.endpoint_unit
#print axioms QuantumLearning.Receiver.Grain.jacobian_error

