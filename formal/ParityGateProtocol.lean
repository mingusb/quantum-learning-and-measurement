import ParityGateLab
import ParityGateFigures

/-!
# The upper bound for any finite circuit in the class
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

variable {n : ℕ}

def win (p : Report n) :=
  (∑ a : Assignment n, ∑ j : Bool, if truth a = bitSign j then (p a j).re else 0)/8^n

def correlation (p : Report n) (a : Assignment n) := ∑ j, bitSign j * (p a j).re
def bias (p : Report n) := (∑ a, truth a * correlation p a)/8^n

theorem circuit_statistics {p : Report n} (h : runLab p) :
    ∃ E : Panel n, interleaved E ∧ win p = success E ∧ bias p = gain E := by
  obtain ⟨E,he,hg⟩ := lab_tester h
  have hr (a : Assignment n) (j : Bool) : (p a j).re = ∑ d, chance E a (d,j) := by
    rw [← hg,Complex.re_sum]
    rfl
  refine ⟨E,he,?_,?_⟩
  · unfold win success
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases ht : truth a = bitSign j <;> simp [ht,hr]
  unfold bias correlation gain
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  simp only [hr,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => mul_left_comm _ _ _

theorem circuit_upper {p : Report n} (h : runLab p) :
    2*win p = 1+bias p ∧ win p ≤ ceiling n := by
  obtain ⟨_,he,ha,hc⟩ := circuit_statistics h
  rw [ha,hc]
  exact ⟨twice_success he,success_bound he⟩

theorem every_forty (m : ℕ) (hm : m = 40) {p : Report m} (h : runLab p) :
    win p < 50088755991115/10^14 := by
  apply (circuit_upper h).2.trans_lt
  rw [hm]
  exact forty.2

end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.circuit_statistics
#print axioms QuantumLearning.SwitchParity.circuit_upper
#print axioms QuantumLearning.SwitchParity.every_forty
