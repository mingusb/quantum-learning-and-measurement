import CertFiniteOrthogonal

/-!
# Two-level probes and their projectors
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

omit [DecidableEq D] in
theorem outer_trace (u : Col D) : (project u).trace = (weight u : ℂ) := by
  rw [project,trace_mul_comm,← pair_self]
  simp [pair,Matrix.trace]

omit [Fintype D] [DecidableEq D] in
theorem outer_pos (u : Col D) : (project u).PosSemidef :=
  posSemidef_self_mul_conjTranspose u

omit [DecidableEq D] in
theorem outer_zero {u v : Col D} (h : pair u v = 0) : project u * project v = 0 := by
  have he : uᴴ * v = 0 := by
    ext ⟨⟩ ⟨⟩
    exact h
  rw [project,project,← Matrix.mul_assoc,Matrix.mul_assoc u uᴴ,he,Matrix.mul_zero,Matrix.zero_mul]

theorem basis_pair (i : D) (u : Col D) : pair (basis i) u = u i () := by
  simp [pair_sum,basis,Matrix.one_apply]

def probe (a b : D) (z : ℂ) : Col D :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (basis a + z • basis b)

omit [DecidableEq D] in
theorem pair_linear (x y u : Col D) (c : ℂ) :
    pair (c • (x+y)) u = conj c * (pair x u + pair y u) := by
  rw [← pair_adj,pair_scale,pair_add,map_mul,map_add,pair_adj,pair_adj]

theorem mixed {a b : D} (h : a ≠ b) (z q : ℂ) :
    pair (probe a b z) (probe a b q) = (1+conj z*q)/2 := by
  have hh : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    rw [← Complex.ofReal_mul,← sq,Real.sq_sqrt (by norm_num),Complex.ofReal_ofNat]
  rw [probe,probe,pair_linear,pair_scale,pair_scale,
    ← pair_adj _ (z • basis b),pair_scale,map_mul,pair_adj,
    basis_pair,basis_pair]
  simp only [basis, Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply_eq,Matrix.one_apply_ne h,Matrix.one_apply_ne (Ne.symm h),smul_eq_mul,
    map_inv₀,Complex.conj_ofReal]
  rw [← mul_add,← mul_assoc,← mul_inv,hh]
  ring

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.outer_trace
#print axioms Phase.Certification.Finite.outer_pos
#print axioms Phase.Certification.Finite.outer_zero
#print axioms Phase.Certification.Finite.basis_pair
#print axioms Phase.Certification.Finite.pair_linear
#print axioms Phase.Certification.Finite.mixed

