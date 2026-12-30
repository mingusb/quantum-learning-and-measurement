import CertFiniteBranch
import Mathlib.Tactic.Module

/-!
# Orthogonal images on the phase-dependent input
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

theorem branch_probe {a b : D} (h : a ≠ b) (z : ℂ) :
    branch a b z * probe a b (-z) = (-z / 3) • probe a b z := by
  have he : probe a b (-z) b () = (Real.sqrt 2 : ℂ)⁻¹ * -z := by
    simp [probe,basis,Matrix.one_apply_ne (Ne.symm h)]
  rw [branch,Matrix.smul_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,off_apply,he]
  unfold probe
  module

omit [DecidableEq D] in
theorem orthogonal_output {x y : Col D} {c : ℂ}
    (he : A * x = c • y) (ho : pair x y = 0) :
    project x * A * project x = 0 := by
  have hz : xᴴ * (A*x) = 0 := by
    rw [he,Matrix.mul_smul]
    have hxy : xᴴ * y = 0 := by
      ext ⟨⟩ ⟨⟩
      exact ho
    rw [hxy,smul_zero]
  rw [project,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc A x,← Matrix.mul_assoc xᴴ,
    hz,Matrix.zero_mul,Matrix.mul_zero]

theorem noise_zero {a b : D} (h : a ≠ b) {z : ℂ} (hz : ‖z‖ = 1) :
    project (probe a b (-z)) * branch a b z * project (probe a b (-z)) = 0 := by
  apply orthogonal_output (branch_probe h z)
  rw [mixed h,map_neg,neg_mul,Complex.conj_mul',hz]
  norm_num

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.branch_probe
#print axioms Phase.Certification.Finite.orthogonal_output
#print axioms Phase.Certification.Finite.noise_zero

