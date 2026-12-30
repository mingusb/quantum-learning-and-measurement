import ParityGateSharp
import ParityGateHidden
import ParityGatePhase

/-!
# Success, bias and the size of the coherent-order advantage
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

theorem one_pair : 926776/10^6 < ceiling 1 ∧ ceiling 1 < 926777/10^6 := by
  have hp := price_bounds
  rw [ceiling,pow_one]
  constructor <;> linarith only [hp.1,hp.2]

theorem pp_forty :
    49911244008885/10^12 < 100*(1-ceiling 40) ∧
    100*(1-ceiling 40) < 49911244008886/10^12 := by
  constructor <;> linarith only [forty.1,forty.2]

theorem relative_bias (n : ℕ) :
    2 * (ceiling n - 1/2) = b^n ∧ 0 < b ∧ b < 1 :=
  ⟨by rw [ceiling]; ring,price_pos,price_bounds.2.trans_lt (by norm_num)⟩

theorem edge_vanishes : Tendsto (fun n => ceiling n - 1/2) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one price_pos.le (relative_bias 1).2.2
  have he : (fun n => ceiling n - 1/2) = (fun n => b^n / 2) := by
    funext n
    rw [ceiling]
    ring
  rw [he]
  simpa using h.div_const 2

theorem separation (n : ℕ) (hn : 0 < n) :
    (∀ j, ∑ a : Assignment n, givenParity j a = 1) ∧
    (∀ a : Assignment n, ∀ j, (switchPort a j)ᴴ * switchPort a j =
       if truth a = bitSign j then 1 else 0) ∧
    IsGreatest {r : ℝ | ∃ p : Report n, runLab p ∧ win p = r}
      ((1 + ((2+Real.sqrt 2)/4)^n)/2) :=
  ⟨fun j => (given_law hn j).1,switch_exact,optimal_ordered n⟩
end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.one_pair
#print axioms QuantumLearning.SwitchParity.pp_forty
#print axioms QuantumLearning.SwitchParity.relative_bias
#print axioms QuantumLearning.SwitchParity.edge_vanishes
#print axioms QuantumLearning.SwitchParity.separation
