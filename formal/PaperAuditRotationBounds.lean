import GateTetraReaderBounds

/-!
# Probabilities of list recovery with a prescribed number of mistakes
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Rotations

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open QuantumLearning.GateTetra

variable {n : ℕ} {X : Label → Mat Space} {s : ℝ} {E : Panel n}
    {C : Mat Space → Prop}

theorem pass_nonneg (h : channelFault X s) (hp : ∀ j, (E j).PosSemidef)
    (m : ℕ) : 0 ≤ pass X E m := by
  have H := expectation_bound h hp (fun _ => 0)
    (fun d => if d ≤ m then 1 else 0) 0 (fun d => by
      split <;> simp)
  rw [zero_mul] at H
  exact H

theorem pass_le (h : channelFault X s) (he : admissibleOn C E)
    (hx : ∀ j, C (X j)) (m : ℕ) : pass X E m ≤ 1 := by
  have H := expectation_bound h he.1 (fun d => if d ≤ m then 1 else 0)
    (fun _ => 1) 1 (fun d => by split <;> simp)
  rw [one_mul,expected_one he hx] at H
  exact H

end QuantumLearning.PaperAudit.Rotations

#print axioms QuantumLearning.PaperAudit.Rotations.pass_nonneg
#print axioms QuantumLearning.PaperAudit.Rotations.pass_le
