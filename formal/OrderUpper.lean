import OrderAchieved
import OrderSupport

/-!
# Uniform bounds separated strictly from all three printed endpoints
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 2300000

open Metrology
variable {a b c : ℝ} {t : ℂ} {Ω : Type} [Fintype Ω] {H : Ω → CM}

def parallelU : ℚ := 2113402999/1000000000
def fixedU : ℚ := 2177868999/1000000000
def jointU : ℚ := 2187461999/1000000000

theorem parallel_upper (hH : ∀ i, (H i).PosSemidef)
    (q : Cube a b 0) (he : ∑ i, H i = shape true a b b 0) :
    oneFisher H phaseState phaseDerivative ≤ (parallelU : ℝ) := by
  apply (upper_design parallel_verified H hH).trans
  rw [he]
  apply check_parallel q
  decide +kernel

theorem fixed_upper (hH : ∀ i, (H i).PosSemidef)
    (q : Slice a b c ‖t‖) (he : ∑ i, H i = shape false a b c t) :
    oneFisher H phaseState phaseDerivative ≤ (fixedU : ℝ) := by
  apply (upper_design fixed_verified H hH).trans
  rw [he]
  apply check_fixed q _ _ (16184/100000) (159408/100000)
  decide +kernel

theorem joint_upper (hH : ∀ i, (H i).PosSemidef)
    (q : Cube a b ‖t‖) (he : ∑ i, H i = shape true a b b t) :
    oneFisher H phaseState phaseDerivative ≤ (jointU : ℝ) := by
  apply (upper_design joint_verified H hH).trans
  rw [he]
  apply check_joint q _ _ (|gain true jointG|/6)
    (average jointG - tr8 ends jointG + 2*(|gain true jointG|/6))
  decide +kernel

theorem strict_upper :
    (parallelU : ℝ) < 2113403/1000000 ∧ (fixedU : ℝ) < 2177869/1000000 ∧
    (jointU : ℝ) < 2187462/1000000 := by
  norm_num [parallelU, fixedU, jointU]

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.parallel_upper
#print axioms Phase.ThreeCalls.fixed_upper
#print axioms Phase.ThreeCalls.joint_upper
#print axioms Phase.ThreeCalls.strict_upper

