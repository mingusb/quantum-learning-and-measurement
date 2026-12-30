import ParityGateMix

/-!
# The real reflection for the two overlapping paths
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

abbrev leftKey : Logical := (0,0)
abbrev rightKey : Logical := (3,1)

def dark (i : Logical) : Bool :=
  decide (i = (2,0) ∨ i = (1,1) ∨ i = (2,3))

def axis (i : Logical) : Col Logical :=
  if i = leftKey then τ • (unitCol leftKey - unitCol rightKey)
  else if i = rightKey then -(τ • (unitCol leftKey + unitCol rightKey))
  else (bitSign (dark i):ℂ) • unitCol i

def observable := lay axis

lemma axis_left : observable * unitCol leftKey = τ • (unitCol leftKey - unitCol rightKey) := by
  rw [observable,lay_eval,axis,ite_eq_left rfl]

lemma axis_right : observable * unitCol rightKey = -(τ • (unitCol leftKey + unitCol rightKey)) := by
  rw [observable,lay_eval,axis,ite_eq_right (by decide : rightKey ≠ leftKey),ite_eq_left rfl]

lemma axis_other (i : Logical) (hl : i ≠ leftKey) (hr : i ≠ rightKey) :
    observable * unitCol i = (bitSign (dark i):ℂ) • unitCol i := by
  rw [observable,lay_eval,axis,ite_eq_right hl,ite_eq_right hr]

lemma observable_square : observable * observable = 1 := by
  have h (i : Logical) : (observable * observable)*unitCol i = unitCol i := by
    rw [Matrix.mul_assoc]
    by_cases hl : i = leftKey
    · subst i
      rw [axis_left,Matrix.mul_smul,Matrix.mul_sub,axis_left,axis_right]
      simp only [smul_sub,smul_neg,smul_smul,tau_self]
      module
    by_cases hr : i = rightKey
    · subst i
      rw [axis_right,Matrix.mul_neg,Matrix.mul_smul,Matrix.mul_add,axis_left,axis_right]
      simp only [smul_add,smul_neg,smul_smul,tau_self]
      module
    rw [axis_other i hl hr,Matrix.mul_smul,axis_other i hl hr]
    cases dark i <;> simp [bitSign]
  ext i j
  have hc := congrArg (fun M : Col Logical => M i ()) (h j)
  change ((observable * observable)*unitCol j) i () = _ at hc
  rw [mul_unitCol] at hc
  simpa [unitCol,Matrix.one_apply] using hc
end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.axis_left
#print axioms QuantumLearning.SwitchParity.axis_right
#print axioms QuantumLearning.SwitchParity.axis_other
#print axioms QuantumLearning.SwitchParity.observable_square
