import DustThreshold
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A second moment on the initial disk
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Population

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


variable {r : ℝ} {c d : ℂ → ℝ} {s : Set ℂ}

open scoped Real

theorem ball_one : volume.real (Metric.ball (0:ℂ) 1) = π := by
  rw [measureReal_def,Complex.volume_ball]
  simp

theorem moment_disk (hr : 0 < r) :
    (∫ z in reference r, ‖z‖^2) = π*r^4/2 := by
  let f := (Iic r).indicator (fun y : ℝ => y^2)
  have h₁ (z : ℂ) : (reference r).indicator (fun u => ‖u‖^2) z = f ‖z‖ := by
    by_cases h : ‖z‖ ≤ r
    · exact (indicator_of_mem (reference_member.mpr h) _).trans
        (indicator_of_mem (show ‖z‖ ∈ Iic r from h) (fun y => y^2)).symm
    · rw [indicator_of_notMem (mt reference_member.mp h)]
      exact (indicator_of_notMem (show ‖z‖ ∉ Iic r from h) (fun y => y^2)).symm
  have h₂ (y : ℝ) : y • f y = (Iic r).indicator (fun u => u^3) y := by
    unfold f
    by_cases h : y ∈ Iic r
    · rw [indicator_of_mem h,indicator_of_mem h,smul_eq_mul]
      ring
    · rw [indicator_of_notMem h,indicator_of_notMem h,smul_zero]
  rw [← integral_indicator (show MeasurableSet (reference r) from measurableSet_closedBall),
    funext h₁,integral_fun_norm_addHaar,Complex.finrank_real_complex,ball_one]
  simp only [show 2-1=1 by rfl,pow_one,h₂]
  rw [setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le hr.le, integral_pow]
  norm_num [smul_eq_mul,nsmul_eq_mul]
  ring

end QuantumLearning.Receiver.Grain.Population

#print axioms QuantumLearning.Receiver.Grain.Population.ball_one
#print axioms QuantumLearning.Receiver.Grain.Population.moment_disk

