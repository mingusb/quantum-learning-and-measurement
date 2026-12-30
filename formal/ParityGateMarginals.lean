import ParityGateBlock

/-!
# Tracing a labelled Choi dyad over either output
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

lemma first_cross (U V : G) (a b : D) :
    (∑ r : D, cross (wire U) (wire V) (r,a) (r,b)) = (Vᴴ*U) b a := by
  simp only [cross_apply,wire,Matrix.mul_apply,Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

lemma next_cross (A B C F : G) (u v : Port) (a b : D) :
    (∑ r : D, cross (ket A B) (ket C F) (u,(r,a)) (v,(r,b))) =
      (Fᴴ*B) b a * cross (wire A) (wire C) u v := by
  rw [← first_cross,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  simp only [cross_apply,ket,star_mul]
  ring

lemma one_swap (a b : D) : (1:G) b a = (1:G) a b := by
  simp [Matrix.one_apply,eq_comm]

lemma single_gate {A : G} (h : Aᴴ*A=1) (a b : D) :
    (∑ r : D, pureChoi (wire A) (r,a) (r,b)) = (1:G) a b := by
  rw [pureChoi,first_cross,h,one_swap a b]

lemma channel_trace {A B : G} (ha : Aᴴ*A=1) (hb : Bᴴ*B=1) :
    preceding 1 (pureChoi (ket A B)) (pureChoi (wire A)) := by
  constructor
  · intro a b
    rw [single_gate ha,mul_one]
  intro u v a b
  rw [pureChoi,next_cross,hb,one_swap a b]; rfl

lemma labelled_trace (i : Label) : preceding 1 (chan i) (pureChoi (wire (pair i).1)) :=
  channel_trace (unitary i).1 (unitary i).2

end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.first_cross
#print axioms QuantumLearning.SwitchParity.next_cross
#print axioms QuantumLearning.SwitchParity.one_swap
#print axioms QuantumLearning.SwitchParity.single_gate
#print axioms QuantumLearning.SwitchParity.channel_trace
#print axioms QuantumLearning.SwitchParity.labelled_trace
