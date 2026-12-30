import DustPolarizations
import DustDisplacement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The magnitude of a weighted impulse under a bounded drift
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

open MeasureTheory

theorem constant_kernel (t : ℝ) : (∫ s in (0:ℝ)..t, t-s) = t^2/2 := by
  rw [intervalIntegral.integral_sub (f := fun _ => t) (g := fun s : ℝ => s) intervalIntegrable_const
    (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id]
  simp only [smul_eq_mul]
  ring

theorem drift_kernel (t L : ℝ) : (∫ s in (0:ℝ)..t, (t-s)*(L*s)) = L*t^3/6 := by
  have he : (fun s : ℝ => (t-s)*(L*s)) = fun s => t*L*s-L*s^2 := by funext s; ring
  rw [he,intervalIntegral.integral_sub (f := fun s => t*L*s) (g := fun s => L*s^2)
    ((by fun_prop : Continuous (fun s => t*L*s)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun s => L*s^2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_id,integral_pow]
  norm_num
  ring

theorem shear_ceiling {E : ℝ → ℂ} {A t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, ‖E s‖ ≤ A) : ‖shear E t‖ ≤ t^2/2*A := by
  have he : (∫ s in (0:ℝ)..t, (t-s)*A) = t^2/2*A := by
    rw [intervalIntegral.integral_mul_const,constant_kernel]
  rw [← he,shear]
  apply intervalIntegral.norm_integral_le_of_norm_le ht _
    ((by fun_prop : Continuous (fun s : ℝ => (t-s)*A)).intervalIntegrable _ _)
  filter_upwards with s hs
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2)]
  exact mul_le_mul_of_nonneg_left (h s (Ioc_subset_Icc_self hs)) (sub_nonneg.mpr hs.2)

theorem shear_drift {E : ℝ → ℂ} {L t : ℝ} (ht : 0 ≤ t) (hE : Continuous E)
    (hd : ∀ s ∈ Icc 0 t, ‖E s-E 0‖ ≤ L*s) :
    ‖shear E t - (t^2/2) • E 0‖ ≤ L*t^3/6 := by
  rw [shear,← constant_kernel t,← intervalIntegral.integral_smul_const,
    ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun s : ℝ => (t-s) • E s)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun s : ℝ => (t-s) • E 0)).intervalIntegrable _ _),
    ← drift_kernel t L]
  apply intervalIntegral.norm_integral_le_of_norm_le ht _
    ((by fun_prop : Continuous (fun s : ℝ => (t-s)*(L*s))).intervalIntegrable _ _)
  filter_upwards with s hs
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2)]
  exact mul_le_mul_of_nonneg_left (hd s (Ioc_subset_Icc_self hs)) (sub_nonneg.mpr hs.2)

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.constant_kernel
#print axioms QuantumLearning.Receiver.Grain.drift_kernel
#print axioms QuantumLearning.Receiver.Grain.shear_ceiling
#print axioms QuantumLearning.Receiver.Grain.shear_drift

