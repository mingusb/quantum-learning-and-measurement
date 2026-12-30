import GateTetraReading

/-!
# The first channel acting on the entangled qutrit pair
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open QuantumLearning.Reset.Ports

variable {n : ℕ}

def bellColumn : Matrix Port Unit ℂ := Matrix.of fun x _ => bell x.2 x.1

lemma bell_column_unit : bellColumnᴴ * bellColumn = 1 := by
  ext i j
  cases i
  cases j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,bellColumn,Matrix.of_apply,
    Fintype.sum_prod_type,Matrix.one_apply_eq]
  simpa only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply] using bell_norm

lemma first_action (C : Mat Port) :
    onRegister C (bellColumn * bellColumnᴴ) = prepare bell * C * (prepare bell)ᴴ := by
  ext ⟨r,x⟩ ⟨t,y⟩
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,prepare,kroneckerMap_apply,
    Matrix.one_apply,onRegister,bellColumn,Matrix.of_apply,Fintype.sum_prod_type]
  simp
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma channel_scale {L : Type} (c : ℂ) (C : Mat Port) (ρ : Mat (D × L)) :
    onRegister C (c • ρ) = c • onRegister C ρ := by
  ext p q
  simp only [onRegister,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

def firstRun (C : Mat Port) (ρ : Mat Unit) :=
  step * onRegister C (bellColumn * ρ * bellColumnᴴ) * stepᴴ

lemma two_steps (C : Mat Port) (ρ : Mat Unit) :
    firstRun C ρ = ρ () () • (wire * C * wireᴴ) := by
  have hr : ρ = ρ () () • (1:Mat Unit) := by ext u v; cases u; cases v; simp
  unfold firstRun
  conv_lhs => rw [hr]
  rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,channel_scale,first_action,
    Matrix.mul_smul,Matrix.smul_mul]
  simp only [wire,Matrix.conjTranspose_mul,Matrix.mul_assoc]

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.bell_column_unit
#print axioms QuantumLearning.GateTetra.first_action
#print axioms QuantumLearning.GateTetra.channel_scale
#print axioms QuantumLearning.GateTetra.two_steps

