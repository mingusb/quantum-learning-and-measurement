import ParityGatePaths

/-!
# Bilinearity of the ordered output and the two rotated assignments
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

lemma out_mix1 (a c : ℂ) (A C B : G) :
    out (a • A + c • C) B = a • out A B + c • out C B := by
  have h : bell (a • A + c • C) = a • bell A + c • bell C := by
    ext i j
    simp only [bell,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  unfold out applyGate
  rw [h]
  simp only [Matrix.mul_add,Matrix.mul_smul]

lemma out_mix2 (a c : ℂ) (A B C : G) :
    out A (a • B + c • C) = a • out A B + c • out A C := by
  have h (x : Col Joint) :
      applyGate (a • B + c • C) x = a • applyGate B x + c • applyGate C x := by
    ext ⟨i,k⟩ j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,applyGate_val,Fin.sum_univ_two]
    ring
  unfold out
  rw [h,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul]

lemma P_linear : P = τ • X + τ • Y := by rw [P,smul_add]
lemma Q_linear : Q = τ • X + -τ • Y := by rw [Q,smul_sub,neg_smul,sub_eq_add_neg]

lemma out_PQ : out P Q =
    (1/2:ℂ) • (out X X - out Y Y - out X Y + out Y X) := by
  rw [P_linear,Q_linear,out_mix1,out_mix2,out_mix2]
  simp only [neg_smul,smul_add,smul_neg,smul_smul,tau_self]
  module

lemma out_QP : out Q P =
    (1/2:ℂ) • (out X X - out Y Y + out X Y - out Y X) := by
  rw [P_linear,Q_linear,out_mix1,out_mix2,out_mix2]
  simp only [smul_add,smul_smul,neg_mul,tau_self]
  module
end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.out_mix1
#print axioms QuantumLearning.SwitchParity.out_mix2
#print axioms QuantumLearning.SwitchParity.P_linear
#print axioms QuantumLearning.SwitchParity.Q_linear
#print axioms QuantumLearning.SwitchParity.out_PQ
#print axioms QuantumLearning.SwitchParity.out_QP
