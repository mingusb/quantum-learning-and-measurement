import DustFocusing

/-!
# From a continuous tide to the position of a pair released from rest
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

structure Run where
  E : ℝ → ℂ
  T : ℝ
  A : ℝ
  ok : Small E T A
  tiny : T^2*A ≤ 1/4

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


variable (p : Run)

def ξ := p.T^2*p.A

theorem nonneg : 0 ≤ p.ξ := mul_nonneg (sq_nonneg _) p.ok.bound

theorem quarter : p.ξ ≤ 1/4 := p.tiny

theorem half : p.T^2*p.A ≤ 1/2 := p.tiny.trans (by norm_num)

theorem last_time : p.T ∈ Icc 0 p.T := right_mem_Icc.mpr p.ok.duration

def track (z : ℂ) : ℝ → ℂ := (p.ok.from_rest z).choose
def speed (z : ℂ) : ℝ → ℂ := (p.ok.from_rest z).choose_spec.choose

theorem motion (z : ℂ) : Trajectory vacuum p.E p.T (p.track z) (p.speed z) ∧
    p.track z 0 = z ∧ p.speed z 0 = 0 := (p.ok.from_rest z).choose_spec.choose_spec

def endpoint (z : ℂ) : ℂ := p.track z p.T

theorem agrees {z : ℂ} {x v : ℝ → ℂ} (h : Trajectory vacuum p.E p.T x v)
    (hx : x 0 = z) (hv : v 0 = 0) : EqOn x (p.track z) (Icc 0 p.T) :=
  (p.ok.unique h (p.motion z).1 (hx.trans (p.motion z).2.1.symm) hv (p.motion z).2.2).1

theorem approximation (z : ℂ) :
    ‖p.endpoint z - z - pull (shear p.E p.T) z‖ ≤ 2*p.ξ^2 * ‖z‖ :=
  p.ok.first_error p.half (p.motion z).1 (p.motion z).2.1 (p.motion z).2.2 p.last_time

theorem shear_bound : ‖shear p.E p.T‖ ≤ p.ξ/2 := by
  exact (shear_ceiling p.ok.duration p.ok.size).trans_eq (by unfold ξ; ring)

theorem close (z : ℂ) : ‖p.endpoint z-z‖ ≤ p.ξ*‖z‖ := by
  have ht := p.ok.displacement_error p.half
    (p.motion z).1 (p.motion z).2.1 (p.motion z).2.2 p.last_time
  have hr := (abs_le.mp ht).2
  change ‖p.endpoint z-z‖ - _ ≤ 2*p.ξ^2 * ‖z‖ at hr
  have hh : 2*p.ξ^2 + ‖shear p.E p.T‖ ≤ p.ξ := by
    nlinarith [p.shear_bound,p.quarter,p.nonneg]
  linarith only [hr,mul_le_mul_of_nonneg_right hh (norm_nonneg z)]

end Run

end QuantumLearning.Receiver.Grain.Uniform

#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.nonneg
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.quarter
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.half
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.last_time
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.motion
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.agrees
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.approximation
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.shear_bound
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.close

