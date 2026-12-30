import ResetBridgeFringeEach

/-!
# The optimal bit diagonalizes the logarithmic derivative
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Fringe

variable {z u w : ℂ}


lemma axis (g : ℂ) : ∃ w : ℂ, ‖w‖ = 1 ∧ g = (‖g‖ : ℂ)*w := by
  by_cases h : g = 0
  · exact ⟨1,norm_one,by simp [h]⟩
  have hn := norm_pos_iff.mpr h
  refine ⟨(‖g‖ : ℂ)⁻¹*g,?_,?_⟩
  · rw [norm_mul,norm_inv,Complex.norm_of_nonneg hn.le,inv_mul_cancel₀ hn.ne']
  · rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hn.ne')]

theorem projector (hw : ‖w‖ = 1) (b : Bool) :
    bit w b * bit w b = bit w b := by
  have h₁ : w * conj w = 1 := by
    rw [Complex.mul_conj,← Complex.sq_norm,hw,one_pow,Complex.ofReal_one]
  have h₂ : conj w * w = 1 := by rw [mul_comm,h₁]
  cases b <;> ext i j : 1 <;> fin_cases i <;> fin_cases j <;>
    norm_num [bit,state,correlation,Matrix.mul_apply,Fin.sum_univ_two,Complex.real_smul,
      mul_assoc] <;> ring_nf <;> norm_num [h₁,h₂]

theorem diagonal (w : ℂ) (r c : ℝ) :
    observable ((r:ℂ)*w) c = (r-c) • bit w true + (-r-c) • bit w false := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [observable,bit,state,correlation,Complex.real_smul,Matrix.smul_apply] <;> ring

theorem spectral (hz : ‖z‖ < 1) (u : ℂ) :
    ∃ w : ℂ, ‖w‖ = 1 ∧
      sld z u = (‖normal z u‖-correction z u) • bit w true +
        (-‖normal z u‖-correction z u) • bit w false ∧
      oneFisher (bit w) (state z) (differential u) = value z u := by
  obtain ⟨w,hw,he⟩ := axis (normal z u)
  refine ⟨w,hw,?_,?_⟩
  · rw [sld,← diagonal,← he]
  · have ha : (w*conj (normal z u)).im = 0 := by
      rw [he,map_mul,Complex.conj_ofReal,mul_left_comm w,Complex.mul_conj,
        ← Complex.ofReal_mul,Complex.ofReal_im]
    have h := metric_gap hz u w
    rw [ha,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_eq_zero,variance,hw,one_pow] at h
    rw [bit_information hz hw,quotient,div_eq_iff (positive_denominator hz hw).ne',h]

end QuantumLearning.GuardedPhase.Fringe

#print axioms QuantumLearning.GuardedPhase.Fringe.projector
#print axioms QuantumLearning.GuardedPhase.Fringe.spectral
