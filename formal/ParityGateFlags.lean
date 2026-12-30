import ParityGateBell

/-!
# Changing between the physical and the Bell coordinates of a flagged output
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

abbrev Logical := Flag × Flag
def decoder : Matrix Joint Logical ℂ :=
  Matrix.of fun x i => bellBasis (x.1,x.2.1) i.1 * (1:Mat Flag) x.2.2 i.2

lemma decoder_unit : decoderᴴ*decoder = 1 := by
  ext ⟨i,k⟩ ⟨j,l⟩
  have h : (bellBasisᴴ*bellBasis) i j = (1:Mat Flag) i j := by rw [bell_ortho]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type] at h
  by_cases he : k=l
  · subst l
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,decoder,
      Matrix.one_apply] using h
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,decoder,
    Matrix.one_apply,he,Ne.symm he]

lemma decoder_complete : decoder*decoderᴴ = 1 := by
  ext ⟨i,a,k⟩ ⟨j,b,l⟩
  have h : (bellBasis*bellBasisᴴ) (i,a) (j,b) = (1:Mat Port) (i,a) (j,b) := by
    rw [bell_complete]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply] at h
  by_cases he : k=l
  · subst l
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,decoder,
      Matrix.one_apply] using h
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,decoder,
    Matrix.one_apply,he]

def payload (A : G) (f : Flag) : Col Joint :=
  Matrix.of fun i _ => τ*A i.1 i.2.1 * (1:Mat Flag) i.2.2 f

lemma decoder_col (i f : Flag) :
    decoder * unitCol (i,f) = payload (pauli i) f := by
  ext x j
  rw [mul_unitCol]
  rfl

lemma payload_gate (A B : G) (f : Flag) :
    applyGate B (payload A f) = payload (B*A) f := by
  ext ⟨i,j,k⟩ l
  rw [applyGate_val]
  simp only [payload,Matrix.of_apply,Matrix.mul_apply,Fin.sum_univ_two]
  ring

lemma payload_negative (A : G) (f : Flag) : payload (-A) f = -payload A f := by
  ext i j
  simp [payload]

end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.decoder_unit
#print axioms QuantumLearning.SwitchParity.decoder_complete
#print axioms QuantumLearning.SwitchParity.decoder_col
#print axioms QuantumLearning.SwitchParity.payload_gate
#print axioms QuantumLearning.SwitchParity.payload_negative
