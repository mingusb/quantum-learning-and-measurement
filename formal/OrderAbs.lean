import OrderGreen

/-!
# Taking coordinatewise absolute values preserves a nonnegative image
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

variable {n : Type} [Fintype n] {H : Matrix n n ℝ}

theorem abs_drop (z : ∀ i j, i ≠ j → H i j ≤ 0) (v : n → ℝ) :
    |v| ⬝ᵥ H *ᵥ |v| ≤ v ⬝ᵥ H *ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.abs_apply]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases ij : i = j
  · subst j
    rw [mul_left_comm, mul_left_comm (v i), ← sq, ← sq, sq_abs]
  rw [mul_left_comm, mul_left_comm (v i), ← abs_mul]
  exact mul_le_mul_of_nonpos_left (le_abs_self _) (z i j ij)

theorem abs_source (p : H.PosSemidef) (z : ∀ i j, i ≠ j → H i j ≤ 0)
    {v : n → ℝ} (h : 0 ≤ H *ᵥ v) : H *ᵥ |v| = H *ᵥ v := by
  let w := |v| - v
  have e : w ⬝ᵥ H *ᵥ v = v ⬝ᵥ H *ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, p.isHermitian.isSymm.eq, dotProduct_comm]
  have hw : 0 ≤ w ⬝ᵥ H *ᵥ v :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (le_abs_self _)) (h i)
  have hw' := p.dotProduct_mulVec_nonneg w
  rw [star_trivial] at hw'
  have l := abs_drop z v
  rw [show |v| = w + v by simp [w], mulVec_add, add_dotProduct, dotProduct_add,
    dotProduct_add] at l
  have g : H *ᵥ w = 0 := p.dotProduct_mulVec_zero_iff.mp (by
    rw [star_trivial]
    linarith only [hw,hw',e,l])
  exact sub_eq_zero.mp ((mulVec_sub H |v| v).symm.trans g)

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.abs_drop
#print axioms Phase.ThreeCalls.abs_source

