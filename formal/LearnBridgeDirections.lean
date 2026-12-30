import LearnBridgeRows
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# One-dimensional filters

A unit vector determines a physical binary effect. Changing just its
amplitude gives a multiplicative family with the prescribed determinant.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

abbrev Vec (D : Type*) := EuclideanSpace ℂ D

variable {D : Type*} [Fintype D] [DecidableEq D] {v : Vec D} {Q : Mat D}

def ray (v : Vec D) : Mat D :=
  replicateCol Unit v.ofLp * (replicateCol Unit v.ofLp)ᴴ

omit [DecidableEq D] in
theorem dot_self (v : Vec D) : star v.ofLp ⬝ᵥ v.ofLp = (‖v‖ : ℂ) ^ 2 := by
  rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    Complex.ofReal_sum, Complex.ofReal_pow]

omit [Fintype D] [DecidableEq D] in
theorem ray_nonneg (v : Vec D) : 0 ≤ ray v := (posSemidef_self_mul_conjTranspose _).nonneg

omit [DecidableEq D] in
theorem ray_projection (hv : ‖v‖ = 1) : IsStarProjection (ray v) := by
  have h : (replicateCol Unit v.ofLp)ᴴ * replicateCol Unit v.ofLp = 1 := by
    ext i j
    rw [conjTranspose_replicateCol, replicateRow_mul_replicateCol_apply, dot_self, hv]
    simp
  refine ⟨?_, (ray_nonneg v).isSelfAdjoint⟩
  unfold IsIdempotentElem ray
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (replicateCol _ _), h, Matrix.mul_one]

omit [DecidableEq D] in
theorem ray_trace (v : Vec D) : Matrix.trace (ray v) = (‖v‖ : ℂ) ^ 2 := by
  rw [ray, trace_mul_comm, conjTranspose_replicateCol]
  simp [Matrix.trace, dot_self]

def turn (Q : Mat D) (z : ℂ) := 1 + (z - 1) • Q

theorem turn_mul (hq : IsStarProjection Q) (z w : ℂ) :
    turn Q z * turn Q w = turn Q (z * w) := by
  unfold turn
  rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm,
    show Q * Q = Q from hq.1, smul_smul, ← add_smul, add_assoc, ← add_smul]
  congr 2
  ring

theorem turn_star (hq : IsStarProjection Q) (z : ℂ) :
    star (turn Q z) = turn Q (star z) := by
  rw [turn, star_add, star_one, star_smul, hq.isSelfAdjoint.star_eq, star_sub,
    star_one, turn]

theorem turn_unitary (hq : IsStarProjection Q) {z : ℂ} (hz : Complex.normSq z = 1) :
    star (turn Q z) * turn Q z = 1 := by
  rw [turn_star hq, turn_mul hq, Complex.star_def, mul_comm, Complex.mul_conj, hz]
  simp [turn]

theorem turn_det (hv : ‖v‖ = 1) (z : ℂ) : (turn (ray v) z).det = z := by
  rw [turn, ray, conjTranspose_replicateCol, ← Matrix.smul_mul, ← replicateCol_smul,
    det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, dot_self, hv]
  simp

theorem turn_mass (Q X : Mat D) (a : ℝ) :
    mass (turn Q a) X = (Matrix.trace X).re + (a - 1) * mass Q X := by
  rw [turn, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.coe_smul, mass,
    add_mul, one_mul, trace_add, Complex.add_re, ← mass_smul]
  rfl

#print axioms ray_projection
#print axioms turn_unitary
#print axioms turn_det
#print axioms turn_mass

end QuantumLearning.Block.Learn
