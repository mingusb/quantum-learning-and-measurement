import ParityGateOverlap
import ParityGatePolarize
import ParityGateRoutes

/-!
# The eight expected answers of the one-pair experiment
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

lemma ol_neg (v w : LVec) : overlapL (-v) w = -overlapL v w := by
  rw [overlapL,Matrix.conjTranspose_neg,Matrix.neg_mul,Matrix.neg_apply]
  rfl

lemma expected_XX : expectation (out X X) = 1 := by
  rw [out_XX,expectation]
  norm_num [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,on00,on31,on10,on21,on12,on20,on11,on23,
    ol_scale,or_scale,ol_add,or_add,ol_sub,or_sub,or_neg,ol_neg,overlap_basis,tau_self,tau_square]

lemma expected_YY : expectation (out Y Y) = 1 := by
  rw [out_YY,expectation]
  norm_num [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,on00,on31,on10,on21,on12,on20,on11,on23,
    ol_scale,or_scale,ol_add,or_add,ol_sub,or_sub,or_neg,ol_neg,overlap_basis,tau_self,tau_square]

lemma expected_XI : expectation (out X 1) = τ := by
  rw [out_XI,expectation]
  norm_num [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,on00,on31,on10,on21,on12,on20,on11,on23,
    ol_scale,or_scale,ol_add,or_add,ol_sub,or_sub,or_neg,ol_neg,overlap_basis,tau_self,tau_square]

lemma expected_IX : expectation (out 1 X) = 1 := by
  rw [out_IX,expectation]
  norm_num [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,on00,on31,on10,on21,on12,on20,on11,on23,
    ol_scale,or_scale,ol_add,or_add,ol_sub,or_sub,or_neg,ol_neg,overlap_basis,tau_self,tau_square]

lemma expected_YZ : expectation (out Y Z) = -τ := by
  rw [out_YZ,expectation]
  norm_num [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,on00,on31,on10,on21,on12,on20,on11,on23,
    ol_scale,or_scale,ol_add,or_add,ol_sub,or_sub,or_neg,ol_neg,overlap_basis,tau_self,tau_square]
  ring_nf

lemma expected_ZY : expectation (out Z Y) = -1 := by
  rw [out_ZY,expectation]
  norm_num [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,on00,on31,on10,on21,on12,on20,on11,on23,
    ol_scale,or_scale,ol_add,or_add,ol_sub,or_sub,or_neg,ol_neg,overlap_basis,tau_self,tau_square]

lemma expected_PQ : expectation (out P Q) = -τ := by
  rw [out_PQ,out_XX,out_YY,out_XY,out_YX,expectation]
  norm_num [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,on00,on31,on10,on21,on12,on20,on11,on23,
    ol_scale,or_scale,ol_add,or_add,ol_sub,or_sub,or_neg,ol_neg,overlap_basis,tau_self,tau_square]
  ring_nf

lemma expected_QP : expectation (out Q P) = -τ := by
  rw [out_QP,out_XX,out_YY,out_XY,out_YX,expectation]
  norm_num [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,on00,on31,on10,on21,on12,on20,on11,on23,
    ol_scale,or_scale,ol_add,or_add,ol_sub,or_sub,or_neg,ol_neg,overlap_basis,tau_self,tau_square]
  ring_nf
end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.ol_neg
#print axioms QuantumLearning.SwitchParity.expected_XX
#print axioms QuantumLearning.SwitchParity.expected_YY
#print axioms QuantumLearning.SwitchParity.expected_XI
#print axioms QuantumLearning.SwitchParity.expected_IX
#print axioms QuantumLearning.SwitchParity.expected_YZ
#print axioms QuantumLearning.SwitchParity.expected_ZY
#print axioms QuantumLearning.SwitchParity.expected_PQ
#print axioms QuantumLearning.SwitchParity.expected_QP
