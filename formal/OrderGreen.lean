import OrderTwist
import OrderSupportMap

/-!
# A positive supersolution for a possibly singular comparison matrix
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

variable {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ}

theorem green (h : H.IsHermitian) : ∃ G : Matrix n n ℝ, H * G * H = H := by
  let d : n → ℝ := RCLike.ofReal ∘ h.eigenvalues
  let r := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) h.eigenvectorUnitary
  have e : H = r (diagonal d) := h.spectral_theorem
  refine ⟨r (diagonal fun i => (d i)⁻¹), ?_⟩
  rw [e, ← map_mul, ← map_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
  exact congrArg (fun f => r (diagonal f)) (funext fun i => mul_inv_mul_cancel _)

theorem point_source_or_kernel (h : H.IsHermitian) (j : n) :
    (∃ v : n → ℝ, H *ᵥ v = 0 ∧ v j ≠ 0) ∨ ∃ v : n → ℝ, H *ᵥ v = Pi.single j 1 := by
  by_cases e : ∃ v : n → ℝ, H *ᵥ v = 0 ∧ v j ≠ 0
  · exact Or.inl e
  obtain ⟨G,hG⟩ := green h
  right
  refine ⟨Gᵀ *ᵥ Pi.single j 1, ?_⟩
  rw [mulVec_mulVec, mulVec_single_one, show H * Gᵀ = (G * H)ᵀ by
    rw [transpose_mul,h.isSymm.eq]]
  funext i
  let u : n → ℝ := Pi.single i 1
  have hz : H *ᵥ (u - (G * H) *ᵥ u) = 0 := by
    rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hG, sub_self]
  have hj : (u - (G * H) *ᵥ u) j = 0 := by
    by_contra a
    exact e ⟨_,hz,a⟩
  change (G * H) j i = _
  simp only [u, Pi.sub_apply, mulVec_single_one, Matrix.col_apply, sub_eq_zero] at hj
  simpa [Pi.single_apply, eq_comm] using hj.symm

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.green
#print axioms Phase.ThreeCalls.point_source_or_kernel

