import GateTetraEncoding

/-!
# The two independent calls on the pair and the one-device tester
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

lemma first_wire (W : Mat Port) (x : Port) (f : Space → ℂ) :
    ∑ j, chain W x j * f j = ∑ a : D, ∑ p : Port, W (a,x.2) p * f (p,x.1,a) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm (f:=fun a p => W (a,x.2) p * f (p,x.1,a))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  simp [chain,ite_mul]

lemma last_wire (W : Mat Port) (x : Port) (f : Space → ℂ) :
    ∑ j, f j * (chain W)ᴴ j x = ∑ a : D, ∑ p : Port, f (p,x.1,a) * star (W (a,x.2) p) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm (f:=fun a p => f (p,x.1,a) * star (W (a,x.2) p))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  simp [chain,mul_ite]

lemma second_action (W A B : Mat Port) :
    onRegister B (W*A*Wᴴ) = chain W * (A ⊗ₖ B) * (chain W)ᴴ := by
  ext x y
  conv_rhs =>
    rw [Matrix.mul_apply,last_wire]
    simp only [Matrix.mul_apply,first_wire,kroneckerMap_apply]
  rw [onRegister,Matrix.of_apply,Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun i _ => ?_
  ring

lemma output_run (A B : Mat Port) (ρ : Mat Unit) :
    onRegister B (firstRun A ρ) =
      ρ () () • (chain wire * (A ⊗ₖ B) * (chain wire)ᴴ) := by
  rw [two_steps,channel_scale,second_action]

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.first_wire
#print axioms QuantumLearning.GateTetra.last_wire
#print axioms QuantumLearning.GateTetra.second_action
#print axioms QuantumLearning.GateTetra.output_run

