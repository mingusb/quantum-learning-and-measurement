import OrderDominance

/-!
# All comparison signs can be aligned on the three-dimensional cube
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000


def cubePhase (u v w : ℂ) : CM :=
  diagonal ![1,-u,-v,-(u*v),-w,-(u*w),-(v*w),u*v*w]

theorem gauge_plate (a b c d : ℝ) {u v w : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    let M := plate a b c d (u*x) (v*y) (w*z)
    (cubePhase u v w)ᴴ * M * cubePhase u v w =
      Matrix.of fun i j => (↑(comparison M i j) : ℂ) := by
  have u0 : u ≠ 0 := by intro h; simp [h] at hu
  have v0 : v ≠ 0 := by intro h; simp [h] at hv
  have w0 : w ≠ 0 := by intro h; simp [h] at hw
  dsimp only
  ext i j
  unfold cubePhase
  rw [diagonal_conjTranspose,mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp [comparison,plate,← Complex.inv_eq_conj hu,← Complex.inv_eq_conj hv,
      ← Complex.inv_eq_conj hw,hu,hv,hw,abs_of_nonneg hx,abs_of_nonneg hy,
      abs_of_nonneg hz] <;> field_simp

theorem budget_plate {a b c d : ℝ} {x y z : ℂ} (p : (plate a b c d x y z).PosSemidef) :
    ∃ s : Ix → ℝ, (∀ j, 0 < s j) ∧ ∀ i,
      charge (plate a b c d x y z) s i ≤ (plate a b c d x y z i i).re := by
  apply paid
  apply comparison_psd p.isHermitian
  obtain ⟨u,hu,ux⟩ := polar x
  obtain ⟨v,hv,vy⟩ := polar y
  obtain ⟨w,hw,wz⟩ := polar z
  have e := gauge_plate a b c d hu hv hw (norm_nonneg x) (norm_nonneg y) (norm_nonneg z)
  rw [← ux, ← vy, ← wz] at e
  rw [← e]
  exact p.conjTranspose_mul_mul_same _

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.gauge_plate
#print axioms Phase.ThreeCalls.budget_plate

