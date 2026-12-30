import CertFiniteSuperpose

/-!
# An affine family of noise branches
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

def off (a b : D) : Mat D := (2:ℂ) • Matrix.single a b 1

def branch (a b : D) (z : ℂ) : Mat D := (3:ℂ)⁻¹ • (z • 1 + off a b)

theorem branch_norm (a b : D) {z : ℂ} (hz : ‖z‖ = 1) : ‖branch a b z‖ ≤ 1 := by
  have h1 : ‖z • (1:Mat D)‖ ≤ 1 := by
    rw [norm_smul,hz,one_mul]; exact echo_op_unitary (by simp)
  have h2 : ‖off a b‖ ≤ 2 := by
    rw [off,norm_smul]
    norm_num
    linarith only [norm_entry_test a b]
  have ht := norm_add_le_of_le h1 h2
  rw [branch,norm_smul]
  norm_num
  linarith only [ht]

theorem probe_unit {a b : D} (h : a ≠ b) {z : ℂ} (hz : ‖z‖ = 1) :
    weight (probe a b z) = 1 := by
  rw [weight,mixed h,Complex.conj_mul',hz]
  norm_num

theorem probe_zero {a b : D} (h : a ≠ b) {z : ℂ} (hz : ‖z‖ = 1) :
    project (probe a b (-z)) * project (probe a b z) = 0 := by
  apply outer_zero
  rw [mixed h,map_neg,neg_mul,Complex.conj_mul',hz]
  norm_num

theorem off_apply (a b : D) (u : Col D) :
    off a b * u = (2*u b ()) • basis a := by
  ext i ⟨⟩
  by_cases h : i = a
  · subst i
    simp [off, Matrix.mul_apply, Matrix.single_apply,basis]
  · simp [off, Matrix.mul_apply,
      basis, Ne.symm h, Matrix.one_apply_ne h]

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.branch_norm
#print axioms Phase.Certification.Finite.probe_unit
#print axioms Phase.Certification.Finite.probe_zero
#print axioms Phase.Certification.Finite.off_apply

