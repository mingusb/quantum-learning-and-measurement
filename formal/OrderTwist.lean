import OrderCoordinates

/-!
# Removing the phase of every parity edge with a single diagonal unitary
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

variable {a b c d : ℝ} {x y z w : ℂ}

def twist (w : ℂ) : CM := diagonal ![1,w,w,w^2,w,w^2,w^2,w^3]

theorem polar (t : ℂ) : ∃ w : ℂ, ‖w‖ = 1 ∧ t = w * (‖t‖:ℂ) := by
  by_cases h : t = 0
  · exact ⟨1,by simp, by simp [h]⟩
  refine ⟨t/(‖t‖:ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]
  · have ht : (‖t‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    rw [div_mul_cancel₀ _ ht]

theorem twisted (hw : ‖w‖ = 1) (a b c d : ℝ) (x y z : ℂ) :
    twist w * plate a b c d x y z * (twist w)ᴴ =
      plate a b c d (w*x) (w*y) (w*z) := by
  have h : w ≠ 0 := by intro h; simp [h] at hw
  ext i j
  unfold twist
  rw [diagonal_conjTranspose,mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp [plate,← Complex.inv_eq_conj hw] <;> field_simp

theorem shift_phase (hw : ‖w‖ = 1) (p : (plate a b c d x y z).PosSemidef) :
    (plate a b c d (w*x) (w*y) (w*z)).PosSemidef := by
  rw [← twisted hw]
  exact p.mul_mul_conjTranspose_same _

theorem unsigned (hw : ‖w‖ = 1) (p : (plate a b c d (w*x) (w*y) (w*z)).PosSemidef) :
    (plate a b c d x y z).PosSemidef := by
  have h : w ≠ 0 := by intro h; simp [h] at hw
  have h' : ‖w⁻¹‖ = 1 := by simp [hw]
  simpa only [inv_mul_cancel_left₀ h] using shift_phase h' p

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.polar
#print axioms Phase.ThreeCalls.twisted
#print axioms Phase.ThreeCalls.shift_phase
#print axioms Phase.ThreeCalls.unsigned

