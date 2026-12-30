import ParityGateMix

/-!
# The ordered output paths on the Pauli basis
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

def out (A B : G) := decoderᴴ * applyGate B (bridge * bell A)

lemma read_payload (i f : Flag) : decoderᴴ * payload (pauli i) f = e i f := by
  rw [← decoder_col,← Matrix.mul_assoc,decoder_unit,Matrix.one_mul]

lemma out_I (B : G) : out 1 B = decoderᴴ * payload B 2 := by
  change decoderᴴ * applyGate B (bridge * bell (pauli 0)) = _
  rw [bridge_col]
  change decoderᴴ * applyGate B (decoder * unitCol (0,2)) = _
  rw [decoder_col,payload_gate]
  change decoderᴴ * payload (B*1) 2 = _
  rw [Matrix.mul_one]

lemma out_X (B : G) : out X B = decoderᴴ * payload B 0 := by
  change decoderᴴ * applyGate B (bridge * bell (pauli 1)) = _
  rw [bridge_col]
  change decoderᴴ * applyGate B (decoder * unitCol (0,0)) = _
  rw [decoder_col,payload_gate]
  change decoderᴴ * payload (B*1) 0 = _
  rw [Matrix.mul_one]

lemma out_Y (B : G) :
    out Y B = -τ • (decoderᴴ * payload (B*Z) 0) + τ • (decoderᴴ * payload B 1) := by
  change decoderᴴ * applyGate B (bridge * bell (pauli 2)) = _
  rw [bridge_col]
  change decoderᴴ * applyGate B (decoder * (-τ • unitCol (3,0) + τ • unitCol (0,1))) = _
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,decoder_col,decoder_col]
  have ha (x y : Col Joint) : applyGate B (-τ • x + τ • y) =
      -τ • applyGate B x + τ • applyGate B y := by
    rw [applyGate, Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul]
    rfl
  rw [ha,payload_gate,payload_gate,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul]
  have h : pauli 0 = 1 := rfl
  rw [h, Matrix.mul_one]
  rfl

lemma out_Z (B : G) : out Z B = decoderᴴ * payload B 3 := by
  change decoderᴴ * applyGate B (bridge * bell (pauli 3)) = _
  rw [bridge_col]
  change decoderᴴ * applyGate B (decoder * unitCol (0,3)) = _
  rw [decoder_col,payload_gate]
  change decoderᴴ * payload (B*1) 3 = _
  rw [Matrix.mul_one]
end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.read_payload
#print axioms QuantumLearning.SwitchParity.out_I
#print axioms QuantumLearning.SwitchParity.out_X
#print axioms QuantumLearning.SwitchParity.out_Y
#print axioms QuantumLearning.SwitchParity.out_Z
