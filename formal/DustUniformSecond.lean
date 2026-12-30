import DustUniformTransfer

/-!
# Quadratic expansion and a uniform cubic bound
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


variable (p : Run)

def secondPoint (z : ℂ) := (1 + twice p.E p.T)*z + pull (shear p.E p.T) z

theorem twice_bound : ‖twice p.E p.T‖ ≤ p.ξ^2 := by
  have h : ∀ s ∈ Icc 0 p.T, ‖shear p.E s‖ ≤ p.T^2*p.A := by
    intro s hs
    refine (shear_ceiling hs.1 (fun t ht => p.ok.size _ (Icc_subset_Icc_right hs.2 ht))).trans ?_
    have he := pow_le_pow_left₀ hs.1 hs.2 2
    exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg s]) p.ok.bound
  have ht := right_mem_Icc.mpr p.ok.duration
  refine (evolve_bound p.ok.bound p.nonneg
    p.ok.size h ht).trans_eq ?_
  unfold ξ
  ring

theorem second_error (z : ℂ) : ‖p.endpoint z-p.secondPoint z‖ ≤ 2*p.ξ^3*‖z‖ := by
  let w := fun _ : ℝ => z
  let u := fun s => pull (shear p.E s) z
  have hw : ContinuousOn w (Icc 0 p.T) := continuousOn_const
  have hu : ContinuousOn u (Icc 0 p.T) := by
    have he := shear_cont p.ok.field
    unfold u pull
    fun_prop
  obtain ⟨h,hx,hv⟩ := p.motion z
  have hc := path_continuous h
  have ht := right_mem_Icc.mpr p.ok.duration
  have hd : ∀ s ∈ Icc 0 p.T, ‖(p.track z-w) s - u s‖ ≤ 2*p.ξ^2*‖z‖ :=
    fun _ hs => p.ok.first_error p.half h hx hv hs
  have hd' := evolve_distance p.ok.bound
    (mul_nonneg (by positivity) (norm_nonneg _))
    p.ok.field p.ok.size (hc.sub hw) hu hd ht
  rw [← evolve_sub p.ok.field hc hw ht] at hd'
  unfold w u at hd'
  rw [evolve_constant,twice_apply] at hd'
  rw [endpoint,motion_eq h p.ok.field hx hv ht,secondPoint]
  convert hd' using 1
  · congr 1
    ring
  · unfold ξ
    ring
end Run

end QuantumLearning.Receiver.Grain.Uniform

#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.twice_bound
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.second_error

