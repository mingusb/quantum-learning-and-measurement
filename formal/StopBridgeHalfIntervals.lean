import StopBridgeHalfJacobian
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

namespace Local
variable {s : ℝ}

open InnerProductSpace

open Complex (I)

theorem range_line (a b : ℝ) (h : a ≤ b) (g : ℝ → ℝ)
    (hc : ContinuousOn g (Set.Icc a b)) (hm : MonotoneOn g (Set.Icc a b)) :
    g '' Set.Icc a b = Set.Icc (g a) (g b) := by
  refine Set.Subset.antisymm ?_ (intermediate_value_Icc h hc)
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨hm (Set.left_mem_Icc.mpr h) ht ht.1,hm ht (Set.right_mem_Icc.mpr h) ht.2⟩

theorem diameter_start : diameter (-8) = -π/2 := by
  rw [diameter,show 16*(-8:ℝ)/(64+(-8)^2) = -1 by norm_num,arctan_neg,arctan_one]
  ring

theorem diameter_end : diameter 8 = π/2 := by
  rw [diameter,show 16*(8:ℝ)/(64+8^2) = 1 by norm_num,arctan_one]
  ring

theorem arc_start : arc 0 = π/2 := by rw [arc,cos_zero,arctan_one];ring

theorem arc_end : arc π = 3*π/2 := by rw [arc,cos_pi,arctan_neg,arctan_one];ring

theorem diameter_continuous : Continuous diameter :=
  continuous_iff_continuousAt.mpr fun t => (diameter_deriv t).continuousAt

theorem arc_continuous : Continuous arc :=
  continuous_iff_continuousAt.mpr fun t => (arc_deriv t).continuousAt

theorem diameter_strict : StrictMonoOn diameter (Set.Icc (-8) 8) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) diameter_continuous.continuousOn ?_
  intro t ht
  rw [interior_Icc] at ht
  rw [(diameter_deriv t).deriv,diameterSlope]
  have hp : 0 < 64-t^2 := by nlinarith [ht.1,ht.2]
  positivity

theorem arc_strict : StrictMonoOn arc (Set.Icc 0 π) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) arc_continuous.continuousOn ?_
  intro t ht
  rw [interior_Icc] at ht
  rw [(arc_deriv t).deriv,arcSlope]
  have hp := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  positivity

theorem diameter_image : diameter '' Set.Icc (-8) 8 = Set.Icc (-π/2) (π/2) := by
  rw [range_line _ _ (by norm_num) _ diameter_continuous.continuousOn diameter_strict.monotoneOn,
    diameter_start,diameter_end]

theorem arc_image : arc '' Set.Icc 0 π = Set.Icc (π/2) (3*π/2) := by
  rw [range_line _ _ pi_pos.le _ arc_continuous.continuousOn arc_strict.monotoneOn,
    arc_start,arc_end]

#print axioms diameter_strict
#print axioms arc_strict
#print axioms diameter_image
#print axioms arc_image
end Local
end Phase.Certification.Integrated
