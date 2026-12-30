import FisherLaw
import PhaseJoint

/-!
# Equal priors, a vanishing outcome and the introductory comparison
-/

noncomputable section
namespace QuantumLearning.PaperDetail

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase

def contribution (x : ℝ) : ℝ := if 0 < x^2 then (2*x)^2 / x^2 else 0

theorem quadratic_example :
    (∀ x : ℝ, HasDerivAt (fun t : ℝ => t^2) (2*x) x) ∧
    contribution 0 = 0 ∧ Tendsto contribution (𝓝[≠] (0:ℝ)) (𝓝 4) := by
  refine ⟨fun x => ?_,by norm_num [contribution],?_⟩
  · have hh := (hasDerivAt_id' x).pow 2
    norm_num at hh
    exact hh
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change x ≠ 0 at hx
  simp only [contribution,sq_pos_of_ne_zero hx,ite_true]
  field_simp
  ring

theorem equal_priors {x y : ℝ} :
    max ((x+(1-y))/2) ((y+(1-x))/2) = (1+|x-y|)/2 := by
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right (by linarith)]; ring
  rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left (by linarith)]; ring

theorem million_example {x y : ℝ} (hx : x = 500006/1000000)
    (hy : (x-1/2)/6 ≤ y-1/2) : 500001/1000000 ≤ y := by linarith

end QuantumLearning.PaperDetail

#print axioms QuantumLearning.PaperDetail.quadratic_example
#print axioms QuantumLearning.PaperDetail.equal_priors
#print axioms QuantumLearning.PaperDetail.million_example

