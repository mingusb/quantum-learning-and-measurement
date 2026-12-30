import ParityGateCircuit
import ParityGateMeans
import ParityGateSwitch

/-!
# An exact separation of the quantum switch from all classically ordered circuits
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

lemma ordered_table (i : Label) : ordered.signed i = ![1,1,τ,1,-τ,-τ,-τ,-1] i := by
  rw [ordered_mean]
  fin_cases i
  · exact expected_XX
  · exact expected_YY
  · exact expected_XI
  · exact expected_IX
  · exact expected_PQ
  · exact expected_QP
  · exact expected_YZ
  · exact expected_ZY

theorem ordered_score : ordered.score = 8*(b:ℂ) := by
  simp only [Recipe.score,ordered_table]
  norm_num [Label,Fin.sum_univ_succ,sign,negBit,b,τ]
  ring

theorem ordered_attains (n : ℕ) : ∃ p : Report n, runLab p ∧ win p = ceiling n :=
  achieve ordered ordered_score n

theorem optimal_ordered (n : ℕ) :
    IsGreatest {r : ℝ | ∃ p : Report n, runLab p ∧ win p = r} ((1 + b^n)/2) := by
  refine ⟨ordered_attains n,?_⟩
  rintro r ⟨p,hp,rfl⟩
  exact (circuit_upper hp).2

theorem precise_gap (n : ℕ) :
    (∀ a : Assignment n, ∃ j, bitSign j = truth a ∧
      (switchPort a j)ᴴ * switchPort a j = 1 ∧ switchPort a (!j) = 0) ∧
    IsLeast {d : ℝ | ∃ p : Report n, runLab p ∧ 1 - win p = d} ((1 - b^n)/2) := by
  obtain ⟨p,hp,he⟩ := ordered_attains n
  refine ⟨switch_no_error,⟨p,hp,?_⟩,?_⟩
  · rw [he,ceiling]
    ring
  rintro d ⟨q,hq,rfl⟩
  have hu := (circuit_upper hq).2
  unfold ceiling at hu
  linarith only [hu]
end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.ordered_table
#print axioms QuantumLearning.SwitchParity.ordered_score
#print axioms QuantumLearning.SwitchParity.ordered_attains
#print axioms QuantumLearning.SwitchParity.optimal_ordered
#print axioms QuantumLearning.SwitchParity.precise_gap
