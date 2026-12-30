import GateTetraFrame
import GateTetraJoint

/-!
# Attainment in a two-qutrit circuit
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

def complement := 1 - frame * frameᴴ
def measure (g : Label) : Mat Port :=
  frame * P g * frameᴴ + if g = 0 then complement else 0

lemma complement_valid : complement.PosSemidef := by
  have he : complementᴴ * complement = complement := by
    unfold complement
    rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
      Matrix.mul_assoc frame frameᴴ,← Matrix.mul_assoc frameᴴ,orthogonal,
      Matrix.one_mul,sub_self,sub_zero]
  exact he ▸ posSemidef_conjTranspose_mul_self _

lemma valid_measure (g : Label) : (measure g).PosSemidef := by
  refine ((valid_P g).mul_mul_conjTranspose_same frame).add ?_
  split
  · exact complement_valid
  exact PosSemidef.zero

lemma sum_measure : ∑ g, measure g = 1 := by
  simp only [measure,Finset.sum_add_distrib,← Matrix.sum_mul,← Matrix.mul_sum,
    add_P,Matrix.mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true,complement]
  abel

lemma test_form (A : Mat Space) (g : Label) :
    form A (both g) (both g) = ((Sᴴ * A * S) g g).re := by
  rw [form,← trace_outer,both,product_outer,← choiOp,gate_prob]

lemma main_effect (g : Label) :
    (Sᴴ * ((chain wire)ᴴ * (frame * P g * frameᴴ) * chain wire) * S) g g =
      (optimum:ℂ) := by
  have he : Sᴴ * ((chain wire)ᴴ * (frame * P g * frameᴴ) * chain wire) * S =
      (frameᴴ * post)ᴴ * P g * (frameᴴ * post) := by
    simp only [post,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [he,Matrix.mul_apply,Finset.sum_eq_single_of_mem g (Finset.mem_univ _)]
  · rw [P,mul_diagonal,conjTranspose_apply,overlap]
    simp [optimum]
    ring
  intro j _ hj
  rw [P,mul_diagonal]
  simp [hj]

lemma detection (g : Label) :
    optimum ≤ form (strategy wire measure g) (both g) (both g) := by
  have hp : (if g = 0 then complement else (0:Mat Port)).PosSemidef := by
    split
    · exact complement_valid
    exact PosSemidef.zero
  have hn := (Complex.nonneg_iff.mp
    (((hp.conjTranspose_mul_mul_same (chain wire)).conjTranspose_mul_mul_same S).diag_nonneg
      (i:=g))).1
  rw [test_form,strategy,measure,Matrix.mul_add,Matrix.add_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.add_apply,main_effect,Complex.add_re,Complex.ofReal_re]
  exact le_add_of_nonneg_right hn

theorem attained : success (strategy wire measure) = optimum := by
  refine le_antisymm (circuit_bound bell bell_norm step step_unitary measure valid_measure sum_measure) ?_
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun g _ => detection g)
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Label = 4 from rfl,nsmul_eq_mul] at hh
  push_cast at hh
  unfold success
  linarith

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.complement_valid
#print axioms QuantumLearning.GateTetra.valid_measure
#print axioms QuantumLearning.GateTetra.sum_measure
#print axioms QuantumLearning.GateTetra.test_form
#print axioms QuantumLearning.GateTetra.main_effect
#print axioms QuantumLearning.GateTetra.detection
#print axioms QuantumLearning.GateTetra.attained

