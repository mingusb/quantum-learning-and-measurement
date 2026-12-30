import GateTetraMargin0
import GateTetraMargin1
import GateTetraMask

/-!
# A rational eigenvalue margin for the integer certificate
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

set_option maxHeartbeats 23000000
set_option maxRecDepth 24000

def margin (i j : Space) : ℤ := 7 * h i j - if i = j then 1 else 0

theorem margin_sectors : ∀ i j : Space,
    margin i j = masked nudge0 addr0 (· = 0) i j + masked nudge1 addr1 (· ≠ 0) i j := by
  decide +kernel

theorem margin_positive : (ofInt margin).PosSemidef := by
  have he : ofInt margin = ofInt (masked nudge0 addr0 (· = 0)) +
      ofInt (masked nudge1 addr1 (· ≠ 0)) := by
    ext i j
    simp only [ofInt,of_apply,margin_sectors,Int.cast_add,Matrix.add_apply]
  rw [he]
  exact (mask_pos nudge0_positive _ _).add (mask_pos nudge1_positive _ _)

theorem strict_positive : (ofInt h).PosDef := by
  have hh : ofInt h = ((7:ℂ)⁻¹) • (1 + ofInt margin) := by
    ext i j
    simp only [ofInt,of_apply,margin,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
      Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.one_apply]
    split <;> push_cast <;> ring
  rw [hh]
  exact (PosDef.one.add_posSemidef margin_positive).smul (inv_pos.mpr (by norm_num))

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.margin_sectors
#print axioms QuantumLearning.GateTetra.margin_positive
#print axioms QuantumLearning.GateTetra.strict_positive

