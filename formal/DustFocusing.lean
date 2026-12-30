import DustEnergy

/-!
# An exact energy integral and a rigorous remainder in the area ratio
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

variable {E : ℝ → ℂ}

theorem impulse_cont (h : Continuous E) : Continuous (impulse E) :=
  continuous_iff_continuousAt.mpr fun t => (impulse_deriv h t).continuousAt

theorem identity_energy (he : Continuous E) (T : ℝ) :
    energy E T = ‖shear E T‖^2/2 - (twice E T).re := by
  let Φ := fun t => deficit E t + (T-t)*change E t
  have hd : ∀ t ∈ uIcc 0 T, HasDerivAt Φ ((T-t)*‖impulse E t‖^2) t := by
    intro t _
    have hp := (deficit_rate he t).fun_add
      (((hasDerivAt_id' t).const_sub T).fun_mul (change_rate he t))
    convert hp using 1
    ring
  have hc : Continuous (fun t => (T-t)*‖impulse E t‖^2) :=
    (continuous_const.sub continuous_id).mul ((impulse_cont he).norm.pow 2)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  have h0 : Φ 0 = 0 := by simp [Φ,deficit,twice,evolve,change,shear,impulse]
  rw [h0,sub_zero] at h
  simpa only [energy,Φ,sub_self,zero_mul,add_zero,deficit] using! h

theorem focusing_error :
    |detPlane - (1-2*energy earth finish)| ≤ 11/10^96 := by
  rw [identity_energy earth_continuous]
  convert jacobian_error using 1
  congr 1
  ring

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.impulse_cont
#print axioms QuantumLearning.Receiver.Grain.identity_energy
#print axioms QuantumLearning.Receiver.Grain.focusing_error

