import DustPolarizations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A Lipschitz bound independent of phase and propagation delay
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1200000
namespace Orbit
variable (o : Orbit)

theorem upper_polar (c t : ℝ) : ‖harmonic c t‖ ≤ 1+c^2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [polar_norm]
  have h := sq_nonneg ((1-c^2)*Real.sin (2*t))
  linear_combination (1-c^2)^2 * Real.sin_sq_add_cos_sq (2*t) + h

theorem chord (s t : ℝ) :
    (Real.cos (2*s) - Real.cos (2*t))^2 + (Real.sin (2*s) - Real.sin (2*t))^2 =
      4*Real.sin (s-t)^2 := by
  rw [Real.sin_sq_eq_half_sub (s-t),mul_sub 2 s t,Real.cos_sub]
  linear_combination Real.sin_sq_add_cos_sq (2*s) + Real.sin_sq_add_cos_sq (2*t)

theorem variation (c s t : ℝ) :
    ‖harmonic c s - harmonic c t‖ ≤ 2*(1+c^2)*|s-t| := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := s-t))
    (show 0 ≤ 2*(1+c^2) by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm,Complex.normSq_apply, Complex.sub_re,Complex.sub_im,
    harmonic,harmonic,mul_pow,sq_abs]
  dsimp
  have h := sq_nonneg ((1-c^2)*(Real.sin (2*s)-Real.sin (2*t)))
  linear_combination (1+c^2)^2 * chord s t + h

def limit : ℝ := |o.strength| * (1+o.aspect^2)

theorem limit_nonneg : 0 ≤ o.limit := by unfold limit; positivity

theorem uniform (t : ℝ) : ‖o.incident t‖ ≤ o.limit := by
  rw [retarded,norm_mul,Complex.norm_real,Real.norm_eq_abs,limit]
  exact mul_le_mul_of_nonneg_left (upper_polar _ _) (abs_nonneg _)

theorem uniform_rate (s t : ℝ) :
    ‖o.incident s - o.incident t‖ ≤ 2*o.limit*|o.omega| * |s-t| := by
  rw [retarded,retarded,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (variation _ _ _) (abs_nonneg o.strength)).trans_eq
  have h : o.angle s - o.angle t = o.omega * (s-t) := by unfold angle; ring
  rw [h,abs_mul,limit]
  ring

theorem continuous : Continuous o.incident := by
  unfold incident binary sky speed angle
  fun_prop

end Orbit

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.Orbit.upper_polar
#print axioms QuantumLearning.Receiver.Grain.Orbit.chord
#print axioms QuantumLearning.Receiver.Grain.Orbit.variation
#print axioms QuantumLearning.Receiver.Grain.Orbit.limit_nonneg
#print axioms QuantumLearning.Receiver.Grain.Orbit.uniform
#print axioms QuantumLearning.Receiver.Grain.Orbit.uniform_rate
#print axioms QuantumLearning.Receiver.Grain.Orbit.continuous

