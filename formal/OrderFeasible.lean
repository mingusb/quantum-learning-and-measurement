import OrderUpper

/-!
# Each attaining experiment lies in its stated symmetry cone
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 2300000

open Metrology

def parSet : Set CM := {F | ∃ a b : ℝ, Cube a b 0 ∧ F = shape true a b b 0}
def fixSet : Set CM := {F | ∃ (a b c : ℝ) (t : ℂ), Slice a b c ‖t‖ ∧ F = shape false a b c t}
def jointSet : Set CM := {F | ∃ (a b : ℝ) (t : ℂ), Cube a b ‖t‖ ∧ F = shape true a b b t}

theorem lifted (all : Bool) (a b c t : ℚ) (F : QMatrix)
    (h : ∀ i j : Fin 8, F i j + (0 : ℚ) = qshape all a b c t i j + (0 : ℚ)) :
    toC F = shape all a b c t := by
  rw [← cast_shape]
  have he : F = qshape all a b c t := by
    ext i j
    simpa only [add_zero] using h i j
  rw [he]

theorem parallel_feasible : toC parallelF ∈ parSet := by
  refine ⟨74767/250000,50233/750000, ?_, ?_⟩
  · constructor <;> norm_num [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos]
  · have h := lifted true (74767/250000) (50233/750000) (50233/750000) (0) parallelF (by decide +kernel)
    push_cast at *
    exact h

theorem fixed_feasible : toC fixedF ∈ fixSet := by
  refine ⟨18063/50000,913/25000,(1/2-18063/50000-913/25000)/2,(-2911/100000 : ℝ), ?_, ?_⟩
  · constructor <;> norm_num [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos]
  · have h := lifted false (18063/50000) (913/25000) ((1/2-18063/50000-913/25000)/2) (-2911/100000) fixedF (by decide +kernel)
    push_cast at *
    exact h

theorem joint_feasible : toC jointF ∈ jointSet := by
  refine ⟨7293/20000,2707/60000,(-20781/1000000 : ℝ), ?_, ?_⟩
  · constructor <;> norm_num [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos]
  · have h := lifted true (7293/20000) (2707/60000) (2707/60000) (-20781/1000000) jointF (by decide +kernel)
    push_cast at *
    exact h

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.lifted
#print axioms Phase.ThreeCalls.parallel_feasible
#print axioms Phase.ThreeCalls.fixed_feasible
#print axioms Phase.ThreeCalls.joint_feasible

