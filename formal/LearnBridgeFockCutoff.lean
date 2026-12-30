import LearnBridgeFockSteps

/-!
# Finite particle cutoffs of the creation and annihilation operators
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}

def raiseOp (k : ℕ) : E →L[ℂ] Op (Space E) := ∑ n ∈ range k, entry n

def lowerOp (k : ℕ) (f : E) : Op (Space E) := (raiseOp k f).adjoint

theorem raise_apply (f : E) (k : ℕ) (u : Space E) :
    raiseOp k f u = ∑ n ∈ range k, put (n+1) (up n f (u n)) := by
  rw [raiseOp,sum_apply,sum_apply]
  exact sum_congr rfl fun n _ => entry_apply f n u

theorem lower_apply (f : E) (k : ℕ) (u : Space E) :
    lowerOp k f u = ∑ n ∈ range k, put n (down n f (u (n+1))) := by
  rw [lowerOp,raiseOp,sum_apply,map_sum,sum_apply]
  exact sum_congr rfl fun n _ => adjoint_entry f n u

theorem raise_put (f : E) (v : Grade E n) (k : ℕ) :
    raiseOp k f (put n v) = if n < k then put (n+1) (up n f v) else 0 := by
  rw [raise_apply]
  by_cases hn : n < k
  · rw [ite_eq_left hn,sum_eq_single_of_mem n (mem_range.mpr hn)]
    · rw [get_put]
    intro i _ hi
    rw [get_other v hi,map_zero,map_zero]
  rw [ite_eq_right hn]
  refine sum_eq_zero fun i hh => ?_
  have hi : i ≠ n := ne_of_lt ((mem_range.mp hh).trans_le (le_of_not_gt hn))
  rw [get_other v hi,map_zero,map_zero]

theorem lower_succ (f : E) (v : Grade E (n+1)) (k : ℕ) :
    lowerOp k f (put (n+1) v) = if n < k then put n (down n f v) else 0 := by
  rw [lower_apply]
  by_cases hn : n < k
  · rw [ite_eq_left hn,sum_eq_single_of_mem n (mem_range.mpr hn)]
    · rw [get_put]
    intro i _ hi
    rw [get_other v (Nat.succ_ne_succ_iff.mpr hi),map_zero,map_zero]
  rw [ite_eq_right hn]
  refine sum_eq_zero fun i hh => ?_
  have hi : i ≠ n := ne_of_lt ((mem_range.mp hh).trans_le (le_of_not_gt hn))
  rw [get_other v (Nat.succ_ne_succ_iff.mpr hi),map_zero,map_zero]

theorem lower_ground (f : E) (v : Grade E 0) (k : ℕ) :
    lowerOp k f (put 0 v) = 0 := by
  rw [lower_apply]
  exact sum_eq_zero fun n _ => by rw [get_other v n.succ_ne_zero,map_zero,map_zero]

#print axioms raise_put
#print axioms lower_succ
#print axioms lower_ground

end Boson
end QuantumLearning.Stationary
