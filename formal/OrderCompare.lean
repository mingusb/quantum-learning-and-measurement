import OrderScale

/-!
# Real comparison matrix and lower bound for a complex quadratic form
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

variable {n : Type} [Fintype n] [DecidableEq n] {M : Mat n}

omit [Fintype n] in
def comparison (M : Mat n) : Matrix n n ℝ :=
  Matrix.of fun i j => if i = j then (M i i).re else -‖M i j‖

omit [Fintype n] in
theorem comparison_symm (h : M.IsHermitian) : (comparison M).IsHermitian := by
  apply isHermitian_iff_isSymm.mpr
  ext i j
  by_cases e : i = j
  · subst j
    rfl
  · simp [comparison,e,Ne.symm e, ← h.apply i j]

theorem comparison_psd (h : M.IsHermitian)
    (p : (Matrix.of fun i j => (↑(comparison M i j) : ℂ)).PosSemidef) :
    (comparison M).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (comparison_symm h) ?_
  intro v
  rw [star_trivial]
  have t := p.dotProduct_mulVec_nonneg (fun i => (v i : ℂ))
  have k : (0:ℂ) ≤ ↑(v ⬝ᵥ comparison M *ᵥ v) := by
    simpa only [dotProduct, mulVec, Matrix.of_apply, Pi.star_apply, Complex.star_def,
      Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul] using t
  exact (Complex.nonneg_iff.mp k).1

omit [DecidableEq n] in
theorem expectation_real (h : M.IsHermitian) (v : n → ℂ) :
    (star v ⬝ᵥ M *ᵥ v).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  have e (a b : n → ℂ) : conj (a ⬝ᵥ b) = star b ⬝ᵥ star a := by
    simp [dotProduct, mul_comm]
  rw [e,star_mulVec,h.eq,star_star,← dotProduct_mulVec]

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.comparison_symm
#print axioms Phase.ThreeCalls.comparison_psd
#print axioms Phase.ThreeCalls.expectation_real

