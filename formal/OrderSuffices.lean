import OrderSquares

/-!
# Sufficiency for every complex fixed-order parameter
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

variable {a b c r : ℝ} {t : ℂ}

theorem slice_hermitian (a b c : ℝ) (t : ℂ) :
    (plate a b c c 0 t t).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  fin_cases i <;> fin_cases j <;> simp [plate]

theorem slice_real (q : Slice a b c r) :
    (plate a b c c 0 r r).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg (slice_hermitian _ _ _ _)
  intro x
  have e : star x ⬝ᵥ (plate a b c c 0 r r) *ᵥ x =
      ((energy a b c r (x 0).re (x 6).re (x 2).re (x 4).re +
        energy a b c r (x 0).im (x 6).im (x 2).im (x 4).im +
        energy a b c r (x 7).re (x 1).re (x 3).re (x 5).re +
        energy a b c r (x 7).im (x 1).im (x 3).im (x 5).im : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp [pow_two,energy,plate,Matrix.mulVec,dotProduct,Fin.sum_univ_eight,Complex.mul_re,
        Complex.mul_im] <;> ring
  rw [e, Complex.nonneg_iff]
  exact ⟨add_nonneg (add_nonneg (add_nonneg (energy_nonneg q _ _ _ _)
    (energy_nonneg q _ _ _ _)) (energy_nonneg q _ _ _ _)) (energy_nonneg q _ _ _ _),rfl⟩

theorem slice_complex (q : Slice a b c ‖t‖) :
    (shape false a b c t).PosSemidef := by
  obtain ⟨w,hw,ht⟩ := polar t
  have hs := shift_phase hw (slice_real q)
  rwa [mul_zero,← ht,plate_last] at hs

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.slice_hermitian
#print axioms Phase.ThreeCalls.slice_real
#print axioms Phase.ThreeCalls.slice_complex

