import GateTetraPositive
import GateTetraGram

/-!
# Completion to four positive effects
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

def P (g : Label) : Mat Label := Matrix.diagonal (fun i => if i = g then 1 else 0)
def C := Sᴴ * W
def J := 1 - S * C
def leftover := Jᴴ * W * J
def effect (g : Label) : Mat Space :=
  Cᴴ * P g * C + if g = 0 then leftover else 0

lemma add_P : ∑ g, P g = 1 := by
  ext i j
  simp [P,Matrix.sum_apply,diagonal_apply,Matrix.one_apply]

lemma valid_P (g : Label) : (P g).PosSemidef := by
  apply PosSemidef.diagonal
  intro i
  change 0 ≤ if i = g then (1:ℂ) else 0
  split <;> norm_num

lemma valid_effect (g : Label) : (effect g).PosSemidef := by
  refine ((valid_P g).conjTranspose_mul_mul_same _).add ?_
  split
  · exact positive.conjTranspose_mul_mul_same J
  exact PosSemidef.zero

lemma cancel : J * S = 0 := by
  rw [J,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,show C * S = 1 from gram,
    Matrix.mul_one,sub_self]

lemma complete : leftover = W - Cᴴ * C := by
  have hc : Cᴴ = W * S := by
    rw [C,conjTranspose_mul,conjTranspose_conjTranspose,positive.isHermitian.eq]
  have hf : Jᴴ * W = W - Cᴴ * C := by
    rw [J,conjTranspose_sub,conjTranspose_one,conjTranspose_mul,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc]
    rfl
  have h0 : Jᴴ * W * S = 0 := by
    rw [hf,Matrix.sub_mul,Matrix.mul_assoc,show C * S = 1 from gram,Matrix.mul_one,hc,sub_self]
  rw [leftover,show Jᴴ * W * J = Jᴴ * W * (1 - S * C) from rfl,
    Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,h0,Matrix.zero_mul,sub_zero,hf]

theorem total : ∑ g, effect g = W := by
  simp only [effect,Finset.sum_add_distrib,← Matrix.sum_mul,← Matrix.mul_sum,
    add_P,Matrix.mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true,complete]
  abel

theorem classified (g : Label) : Sᴴ * effect g * S = P g := by
  have h0 : (if g = 0 then leftover else (0:Mat Space)) * S = 0 := by
    split
    · rw [leftover,Matrix.mul_assoc,cancel,Matrix.mul_zero]
    rw [Matrix.zero_mul]
  rw [effect,Matrix.mul_assoc,Matrix.add_mul,h0,add_zero,Matrix.mul_assoc,
    show C * S = 1 from gram,Matrix.mul_one,← Matrix.mul_assoc,
    ← conjTranspose_mul,show C * S = 1 from gram,conjTranspose_one,Matrix.one_mul]

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.add_P
#print axioms QuantumLearning.GateTetra.valid_P
#print axioms QuantumLearning.GateTetra.valid_effect
#print axioms QuantumLearning.GateTetra.cancel
#print axioms QuantumLearning.GateTetra.complete
#print axioms QuantumLearning.GateTetra.total
#print axioms QuantumLearning.GateTetra.classified

