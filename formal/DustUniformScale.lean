import DustUniformAngle

/-!
# Varying the applied tide has different effects on gross and net contacts
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

open scoped Real

variable (F : ℝ → ℂ) (a T A : ℝ)

theorem impulse_scale (s : ℝ) : impulse (fun t => a • F t) s = a • impulse F s :=
  intervalIntegral.integral_smul a F

theorem shear_scale : shear (fun t => a • F t) T = a • shear F T := by
  unfold shear
  simp_rw [fun s => smul_comm (T-s) a (F s)]
  exact intervalIntegral.integral_smul a _

theorem energy_scale : energy (fun t => a • F t) T = a^2 * energy F T := by
  unfold energy
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [impulse_scale,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem expansions (ha : 0 ≤ a) (hT : 0 ≤ T) (hA : 0 ≤ A)
    (hc : Continuous F) (h : ∀ t ∈ Icc 0 T, ‖F t‖ ≤ A) (hs : a*T^2*A ≤ 1/4)
    {r : ℝ} (hr : 0 < r) :
    ∃ p : Run, p.E = (fun t => a • F t) ∧ p.T = T ∧
      |p.newly r - a*‖shear F T‖/(2*π)| ≤ 7/2*(a*T^2*A)^2 ∧
      |p.newly r - p.missed r - a^2*energy F T/2| ≤ 4*(a*T^2*A)^3 := by
  have he : T^2*(a*A) = a*T^2*A := by ring
  have hu : T^2*(a*A) ≤ 1/4 := he.trans_le hs
  have hv : Small (fun t => a • F t) T (a*A) := by
    refine ⟨hT,mul_nonneg ha hA,by fun_prop,?_,hu.trans_lt (by norm_num)⟩
    intro t ht
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (h t ht) ha
  let p : Run := ⟨_,_,_,hv,hu⟩
  have hk : p.ξ = a*T^2*A := he
  have hm : p.magnitude = a*‖shear F T‖ := by
    change ‖shear (fun t => a • F t) T‖ = _
    rw [shear_scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
  have hg : energy p.E p.T = a^2*energy F T := energy_scale F a T
  refine ⟨p,rfl,rfl,?_,?_⟩
  · rw [← hm,← hk]
    exact p.angular_bound hr
  · rw [← hg,← hk]
    exact p.count_error hr

end QuantumLearning.Receiver.Grain.Uniform

#print axioms QuantumLearning.Receiver.Grain.Uniform.impulse_scale
#print axioms QuantumLearning.Receiver.Grain.Uniform.shear_scale
#print axioms QuantumLearning.Receiver.Grain.Uniform.energy_scale
#print axioms QuantumLearning.Receiver.Grain.Uniform.expansions

