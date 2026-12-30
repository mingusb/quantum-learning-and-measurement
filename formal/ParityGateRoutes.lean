import ParityGatePaths

/-!
# The six individual outputs and two cross terms of the ordered experiment
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

lemma read_I (f : Flag) : decoderᴴ * payload 1 f = e 0 f := read_payload 0 f
lemma read_X (f : Flag) : decoderᴴ * payload X f = e 1 f := read_payload 1 f
lemma read_Y (f : Flag) : decoderᴴ * payload Y f = e 2 f := read_payload 2 f
lemma read_Z (f : Flag) : decoderᴴ * payload Z f = e 3 f := read_payload 3 f

lemma out_XX : out X X = e 1 0 := by rw [out_X,read_X]
lemma out_YY : out Y Y = τ • e 1 0 + τ • e 2 1 := by
  rw [out_Y,gate_products.2.2.2.2.2.1,payload_negative,Matrix.mul_neg,read_X,read_Y]
  module
lemma out_XI : out X 1 = e 0 0 := by rw [out_X,read_I]
lemma out_IX : out 1 X = e 1 2 := by rw [out_I,read_X]
lemma out_XY : out X Y = e 2 0 := by rw [out_X,read_Y]

lemma out_YX : out Y X = -τ • e 2 0 + τ • e 1 1 := by
  have hh : X * Z = Y := by
    rw [← gate_products.2.2.2.1,← Matrix.mul_assoc,gate_products.1,Matrix.one_mul]
  rw [out_Y,hh,read_Y,read_X]

lemma out_YZ : out Y Z = τ • e 0 0 + τ • e 3 1 := by
  rw [out_Y,gate_products.2.2.1,payload_negative,Matrix.mul_neg,read_I,read_Z]
  module
lemma out_ZY : out Z Y = e 2 3 := by rw [out_Z,read_Y]
end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.read_I
#print axioms QuantumLearning.SwitchParity.read_X
#print axioms QuantumLearning.SwitchParity.read_Y
#print axioms QuantumLearning.SwitchParity.read_Z
#print axioms QuantumLearning.SwitchParity.out_XX
#print axioms QuantumLearning.SwitchParity.out_YY
#print axioms QuantumLearning.SwitchParity.out_XI
#print axioms QuantumLearning.SwitchParity.out_IX
#print axioms QuantumLearning.SwitchParity.out_XY
#print axioms QuantumLearning.SwitchParity.out_YX
#print axioms QuantumLearning.SwitchParity.out_YZ
#print axioms QuantumLearning.SwitchParity.out_ZY
