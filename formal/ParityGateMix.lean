import ParityGateFlags

/-!
# An explicit isometry between the two calls of one ordered trial
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

variable {A B : Type} [Fintype A] [DecidableEq A]

lemma column_dot (i j : A) : (unitCol i)ᴴ * unitCol j =
    if i=j then (1:Mat Unit) else 0 := by
  ext r s
  cases r; cases s
  rw [mul_unitCol]
  by_cases h : i = j
  · simp [unitCol,h]
  simp [unitCol,h,Ne.symm h]

omit [Fintype A] [DecidableEq A] in
def lay (v : A → Col B) : Matrix B A ℂ := Matrix.of fun i j => v j i ()

lemma lay_eval (v : A → Col B) (j : A) : lay v * unitCol j = v j := by
  ext i k
  cases k
  rw [mul_unitCol]
  rfl

omit [Fintype A] in
lemma lay_iso [Fintype B] (v : A → Col B)
    (h : ∀ i j, (v i)ᴴ * v j = if i = j then 1 else 0) :
    (lay v)ᴴ * lay v = 1 := by
  ext i j
  have he := congrArg (fun M : Mat Unit => M () ()) (h i j)
  by_cases hs : i = j
  · subst j
    simpa [lay, Matrix.mul_apply] using he
  simpa [lay,Matrix.mul_apply,Matrix.one_apply,hs] using he

abbrev e (a f : Flag) := unitCol (a,f)

def mixCol : Flag → Col Logical :=
  ![e 0 2, e 0 0, -τ • e 3 0 + τ • e 0 1, e 0 3]

lemma mix_unit : (lay mixCol)ᴴ * lay mixCol = 1 := by
  apply lay_iso
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mixCol,e,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.mul_add,
      Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,column_dot,smul_smul,tau_self]
  module

def bridge := decoder * lay mixCol * bellBasisᴴ

lemma bridge_iso : bridgeᴴ * bridge = 1 := by
  unfold bridge
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc decoderᴴ decoder,decoder_unit,Matrix.one_mul,
    ← Matrix.mul_assoc (lay mixCol)ᴴ (lay mixCol),mix_unit,Matrix.one_mul,bell_complete]

lemma bridge_col (i : Flag) :
    bridge * bell (pauli i) = decoder * mixCol i := by
  rw [bridge,Matrix.mul_assoc,bell_coordinate,Matrix.mul_assoc,lay_eval]
end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.column_dot
#print axioms QuantumLearning.SwitchParity.lay_eval
#print axioms QuantumLearning.SwitchParity.lay_iso
#print axioms QuantumLearning.SwitchParity.mix_unit
#print axioms QuantumLearning.SwitchParity.bridge_iso
#print axioms QuantumLearning.SwitchParity.bridge_col
