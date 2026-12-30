import OrderTraceTotal

/-!
# Permutation of complete channel slots and restriction to the phase channels
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000


def permutePins : Triple ≃ Triple := cycleIx.prodCongr cycleIx
def relabel3 (G : Mat Triple) := G.submatrix permutePins permutePins
def relabelLab (B : Matrix Lab Triple ℂ) := B.submatrix id permutePins

theorem relabel_tensor (X Y Z : Device) : relabel3 (tensor3 X Y Z) = tensor3 Z X Y := by
  ext i j
  simp only [relabel3, Matrix.submatrix_apply,tensor3,ports,Matrix.of_apply]
  have t (k : Triple) : permutePins k = (turn k.1, turn k.2) := rfl
  simp only [t,(bits _).1,(bits _).2.1,(bits _).2.2.1]
  ring

theorem whole_rotate (G : Mat Triple) (X Y Z : Device) :
    (relabel3 G * tensor3 X Y Z).trace = (G * tensor3 Y Z X).trace := by
  rw [← relabel_tensor Y Z X,relabel3,relabel3,
    Matrix.submatrix_mul_equiv G _ permutePins permutePins permutePins]
  exact permutePins.sum_comp fun i => (G * tensor3 Y Z X) i i

theorem relabel_gram (B : Matrix Lab Triple ℂ) :
    (relabelLab B)ᴴ * relabelLab B = relabel3 (Bᴴ * B) := by
  ext i j
  simp [relabelLab,relabel3,Matrix.mul_apply]

theorem relabel_copy (B : Matrix Lab Triple ℂ) :
    relabelLab B * copyBasis Ix = cols (B * copyBasis Ix) := by
  ext i j
  simp [Matrix.mul_apply,copyBasis,mul_ite,cols,relabelLab]
  rfl

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.relabel_tensor
#print axioms Phase.ThreeCalls.whole_rotate
#print axioms Phase.ThreeCalls.relabel_gram
#print axioms Phase.ThreeCalls.relabel_copy

