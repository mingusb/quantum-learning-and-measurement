import ReceiverDecisionPulse

/-!
# Finite sequences of rotations in the same two-dimensional space
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


variable {E ι : Type*}

theorem initial_rotation : Run E Qubit (fun _ => rotated 0) (fun _ _ => 0) := by
  apply Run.start
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [qubit_norm,rotated,ket_zero,ket_one]

theorem train (r : ι → E → ℝ) (s : Finset ι) :
    Run E Qubit (fun x => rotated (∑ i ∈ s, r i x))
      (fun x y => ∑ i ∈ s, |r i x-r i y|) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (initial_rotation (E:=E))
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj,add_comm (r j _),add_comm |r j _-r j _|]
    exact add_pulse ih (r j)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def realized (L : Phase E) := Run E Qubit (fun x => rotated (L.eval x)) (fun x y => ‖x-y‖)

theorem realization (L : Phase E) : realized L := by
  have h := add_pulse (a:=fun _ : E => 0) initial_rotation (fun x => L.eval x)
  simp only [zero_add] at h
  refine Run.relax (fun x y => ?_) h
  rw [← map_sub]
  exact L.bound _

theorem observed {A : Type*} [Fintype A] {L : Phase E} (h : realized L) (M : Readout A) :
    (experiment h (implement M)).law = (coherent L M).law := by
  funext x
  exact implemented M _

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.initial_rotation
#print axioms QuantumLearning.Receiver.Decision.train
#print axioms QuantumLearning.Receiver.Decision.realization
#print axioms QuantumLearning.Receiver.Decision.observed

