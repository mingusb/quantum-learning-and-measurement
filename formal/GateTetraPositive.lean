import GateTetraMask
import GateTetraSector0
import GateTetraSector1

/-!
# A positive total on all 81 input and output indices
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

set_option maxHeartbeats 14000000
set_option maxRecDepth 22000

theorem sectors : ∀ i j : Space,
    h i j = masked part0 addr0 (· = 0) i j + masked part1 addr1 (· ≠ 0) i j := by
  decide +kernel

theorem integer_pos : (ofInt h).PosSemidef := by
  have he : ofInt h = ofInt (masked part0 addr0 (· = 0)) + ofInt (masked part1 addr1 (· ≠ 0)) := by
    ext i j
    simp only [ofInt,of_apply,sectors,Int.cast_add,Matrix.add_apply]
  rw [he]
  exact (mask_pos part0_positive _ _).add (mask_pos part1_positive _ _)

theorem positive : W.PosSemidef := by
  have he : W = ((Z:ℂ)⁻¹) • ((V:ℂ) • ofInt h + (R:ℂ) • (1 : Mat Space)) := by
    ext i j
    simp only [W,of_apply,w,Int.cast_add,Int.cast_mul,Matrix.smul_apply,smul_eq_mul,
      Matrix.add_apply,ofInt,Matrix.one_apply]
    split <;> simp [div_eq_mul_inv,mul_comm]
  rw [he]
  exact ((integer_pos.smul (by norm_num [V] : (0:ℂ) ≤ V)).add
    (PosSemidef.one.smul (by norm_num [R] : (0:ℂ) ≤ R))).smul
      (by apply inv_nonneg.mpr; norm_num [Z] : (0:ℂ) ≤ (Z:ℂ)⁻¹)

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.sectors
#print axioms QuantumLearning.GateTetra.integer_pos
#print axioms QuantumLearning.GateTetra.positive

