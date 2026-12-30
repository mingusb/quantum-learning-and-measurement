import PaperAuditHeraldMixer
import PaperAuditHeraldCubes

/-!
# Three uses of the same gate in a fixed order
-/

noncomputable section
namespace QuantumLearning.GateTetra.Herald

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

def ket (M : Mat D) : Port → ℂ := fun i => M i.1 i.2
def oracle (g : Label) : Mat Port := gate g ⊗ₖ (1:Mat D)

lemma valid_oracle (g : Label) : (oracle g)ᴴ * oracle g = 1 := by
  rw [oracle,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,gate_valid,
    Matrix.one_mul,one_kronecker_one]

lemma traverse (g : Label) (M : Mat D) : oracle g *ᵥ ket M = ket (gate g * M) := by
  ext ⟨i,j⟩
  simp [oracle,ket,mulVec,dotProduct,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.one_apply]

lemma transpose_action (M : Mat D) : exchange *ᵥ ket M = ket Mᵀ := by
  ext ⟨i,j⟩
  simp [ket,exchange,mulVec,dotProduct,ite_mul]

lemma interchange (M : Mat D) :
    mix *ᵥ ket M = direct • ket M + rotated • ket Mᵀ := by
  rw [mix,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,transpose_action]

lemma actual_inverse (g : Label) : gate g * (gate g)ᵀ = 1 := by
  have ht : (gate g)ᵀ = (gate g)ᴴ := by ext i j; simp [gate]
  rw [ht]
  exact mul_eq_one_comm.mp (gate_valid g)

def experiment (g : Label) :=
  oracle g *ᵥ (oracle g *ᵥ (mix *ᵥ (oracle g *ᵥ ket bell)))

lemma experiment_eq (g : Label) :
    experiment g = (f : ℂ) •
      (direct • ket (gate g * gate g * gate g) + rotated • ket (gate g)) := by
  have hi : ket bell = (f : ℂ) • ket 1 := rfl
  simp only [experiment,hi,mulVec_smul,traverse,Matrix.mul_one,interchange,mulVec_add,
    actual_inverse,← Matrix.mul_assoc]

#print axioms valid_oracle
#print axioms traverse
#print axioms interchange
#print axioms experiment_eq
end QuantumLearning.GateTetra.Herald
