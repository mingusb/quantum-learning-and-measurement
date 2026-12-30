import StopBridgeSymmetry

open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
namespace Queries

variable {H : Fin p → Mat n} {Θ Ψ : Operation n n} {X R : Mat n}

theorem inv_nonnegative (m : ℕ) : 0 ≤ (m : ℂ)⁻¹ := by
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.nonneg_iff]
  simp

theorem test_positive {X Y : Mat n} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    0 ≤ (X * Y).trace := by
  obtain ⟨B,hb⟩ := thin_gram hx
  rw [← hb,Matrix.trace_mul_comm,← Matrix.mul_assoc,Matrix.trace_mul_cycle]
  exact (hy.mul_mul_conjTranspose_same B).trace_nonneg

omit [DecidableEq n] in
theorem scaled_projection (hh : X.IsHermitian) {m : ℕ} (hm : 0 < m)
    (hs : X*X = (m : ℂ) • X) : X.PosSemidef := by
  have hp := (Matrix.posSemidef_conjTranspose_mul_self X).smul (inv_nonnegative m)
  rwa [hh.eq,hs,smul_smul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'),one_smul] at hp

theorem symmetric : (1 + flipOp n).PosSemidef := by
  apply scaled_projection (Matrix.isHermitian_one.add flip_hermitian) (show 0 < 2 by decide)
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,flip_square,
    Nat.cast_ofNat,two_smul,add_comm (flipOp n) 1]

theorem antisymmetric : (1 - flipOp n).PosSemidef := by
  apply scaled_projection (Matrix.isHermitian_one.sub flip_hermitian) (show 0 < 2 by decide)
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,flip_square,
    Nat.cast_ofNat,two_smul,← neg_sub 1 (flipOp n),sub_neg_eq_add]

theorem maximally_entangled [Nonempty n] : (bell n).PosSemidef :=
  scaled_projection bell_hermitian Fintype.card_pos bell_square

theorem perpendicular [Nonempty n] :
    ((Fintype.card n : ℂ) • (1 : Mat (n × n)) - bell n).PosSemidef := by
  have hh := (show (1 : Mat (n × n)).IsHermitian from Matrix.isHermitian_one).smul
    (show IsSelfAdjoint (Fintype.card n : ℂ) from star_natCast _)
  apply scaled_projection (hh.sub bell_hermitian) (Fintype.card_pos (α:=n))
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.mul_one,bell_square,sub_self,sub_zero]

#print axioms test_positive
#print axioms symmetric
#print axioms antisymmetric
#print axioms maximally_entangled
#print axioms perpendicular
end Queries
end Phase.Operations
