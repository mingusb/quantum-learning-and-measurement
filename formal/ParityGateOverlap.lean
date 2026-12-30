import ParityGatePlates

/-!
# Coordinates for evaluating the signed measurement
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

abbrev LVec := Col Logical

def overlapL (u v : LVec) := (uᴴ*v) () ()

lemma ol_add (u v w : LVec) :
    overlapL (u+v) w = overlapL u w + overlapL v w := by
  rw [overlapL,Matrix.conjTranspose_add,Matrix.add_mul,Matrix.add_apply]
  rfl
lemma ol_sub (u v w : LVec) :
    overlapL (u-v) w = overlapL u w - overlapL v w := by
  rw [overlapL,Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.sub_apply]
  rfl
lemma ol_scale (a : ℂ) (v w : LVec) :
    overlapL (a • v) w = star a * overlapL v w := by
  rw [overlapL,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_apply]
  rfl
lemma or_add (u v w : LVec) :
    overlapL u (v+w) = overlapL u v + overlapL u w := by
  rw [overlapL,Matrix.mul_add,Matrix.add_apply]
  rfl
lemma or_sub (u v w : LVec) :
    overlapL u (v-w) = overlapL u v - overlapL u w := by
  rw [overlapL,Matrix.mul_sub,Matrix.sub_apply]
  rfl
lemma or_scale (a : ℂ) (v w : LVec) :
    overlapL v (a • w) = a * overlapL v w := by
  rw [overlapL,Matrix.mul_smul,Matrix.smul_apply]
  rfl
lemma or_neg (v w : LVec) : overlapL v (-w) = -overlapL v w := by
  rw [overlapL,Matrix.mul_neg,Matrix.neg_apply]
  rfl
lemma overlap_basis (a f b g : Flag) :
    overlapL (e a f) (e b g) = if (a,f)=(b,g) then 1 else 0 := by
  rw [overlapL,e,e,column_dot]
  split <;> simp

def expectation (v : LVec) := overlapL v (observable * v)

lemma on00 : observable * e 0 0 = τ • (e 0 0 - e 3 1) := axis_left
lemma on31 : observable * e 3 1 = -(τ • (e 0 0 + e 3 1)) := axis_right
lemma on10 : observable * e 1 0 = e 1 0 := by
  rw [e,axis_other _ (by decide) (by decide)]
  have h : dark (1,0) = false := by decide
  simp [h,bitSign]
lemma on21 : observable * e 2 1 = e 2 1 := by
  rw [e,axis_other _ (by decide) (by decide)]
  have h : dark (2,1) = false := by decide
  simp [h,bitSign]
lemma on12 : observable * e 1 2 = e 1 2 := by
  rw [e,axis_other _ (by decide) (by decide)]
  have h : dark (1,2) = false := by decide
  simp [h,bitSign]
lemma on20 : observable * e 2 0 = -e 2 0 := by
  rw [e,axis_other _ (by decide) (by decide)]
  have h : dark (2,0) = true := by decide
  simp [h,bitSign]
lemma on11 : observable * e 1 1 = -e 1 1 := by
  rw [e,axis_other _ (by decide) (by decide)]
  have h : dark (1,1) = true := by decide
  simp [h,bitSign]
lemma on23 : observable * e 2 3 = -e 2 3 := by
  rw [e,axis_other _ (by decide) (by decide)]
  have h : dark (2,3) = true := by decide
  simp [h,bitSign]

end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.ol_add
#print axioms QuantumLearning.SwitchParity.ol_sub
#print axioms QuantumLearning.SwitchParity.ol_scale
#print axioms QuantumLearning.SwitchParity.or_add
#print axioms QuantumLearning.SwitchParity.or_sub
#print axioms QuantumLearning.SwitchParity.or_scale
#print axioms QuantumLearning.SwitchParity.or_neg
#print axioms QuantumLearning.SwitchParity.overlap_basis
#print axioms QuantumLearning.SwitchParity.on00
#print axioms QuantumLearning.SwitchParity.on31
#print axioms QuantumLearning.SwitchParity.on10
#print axioms QuantumLearning.SwitchParity.on21
#print axioms QuantumLearning.SwitchParity.on12
#print axioms QuantumLearning.SwitchParity.on20
#print axioms QuantumLearning.SwitchParity.on11
#print axioms QuantumLearning.SwitchParity.on23
