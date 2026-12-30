import DustUniformDet

/-!
# Comparison with linear growth of the impulse
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


variable (p : Run)

theorem kernel (T B : ℝ) :
    (∫ s in (0:ℝ)..T, (T-s)*(s*B)^2) = (T^2*B)^2/12 := by
  have he : (fun s : ℝ => (T-s)*(s*B)^2) = fun s => T*B^2*s^2-B^2*s^3 := by
    funext s
    ring
  rw [he,intervalIntegral.integral_sub (f := fun s => T*B^2*s^2) (g := fun s => B^2*s^3)
    ((by fun_prop : Continuous (fun s : ℝ => T*B^2*s^2)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun s : ℝ => B^2*s^3)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_pow,integral_pow]
  norm_num
  ring

theorem impulse_upper {t : ℝ} (ht : t ∈ Icc 0 p.T) :
    ‖impulse p.E t‖ ≤ t*p.A := by
  have h : (∫ _ in (0:ℝ)..t, p.A) = t*p.A := by
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rw [← h,impulse]
  apply intervalIntegral.norm_integral_le_of_norm_le ht.1 _ intervalIntegrable_const
  filter_upwards with s hs
  exact p.ok.size s ⟨hs.1.le,hs.2.trans ht.2⟩

theorem energy_int : IntervalIntegrable
    (fun t => (p.T-t)*‖impulse p.E t‖^2) volume 0 p.T :=
  ((continuous_const.sub continuous_id).mul ((impulse_cont p.ok.field).norm.pow 2)
    ).intervalIntegrable _ _

theorem energy_upper : energy p.E p.T ≤ p.ξ^2/12 := by
  rw [ξ,← kernel,energy]
  refine intervalIntegral.integral_mono_on p.ok.duration p.energy_int
    ((by fun_prop : Continuous (fun s : ℝ => (p.T-s)*(s*p.A)^2)).intervalIntegrable _ _) ?_
  intro s hs
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (p.impulse_upper hs) 2) (sub_nonneg.mpr hs.2)

theorem energy_lower {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ t ∈ Icc 0 p.T, t*B ≤ ‖impulse p.E t‖) :
    (p.T^2*B)^2/12 ≤ energy p.E p.T := by
  rw [← kernel,energy]
  refine intervalIntegral.integral_mono_on p.ok.duration
    ((by fun_prop : Continuous (fun s : ℝ => (p.T-s)*(s*B)^2)).intervalIntegrable _ _) p.energy_int ?_
  intro s hs
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hs.1 hb) (h s hs) 2) (sub_nonneg.mpr hs.2)

theorem energy_nonneg : 0 ≤ energy p.E p.T :=
  intervalIntegral.integral_nonneg p.ok.duration fun _ ht =>
    mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _)

end Run

end QuantumLearning.Receiver.Grain.Uniform

#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.kernel
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.impulse_upper
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.energy_int
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.energy_upper
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.energy_lower
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.energy_nonneg

