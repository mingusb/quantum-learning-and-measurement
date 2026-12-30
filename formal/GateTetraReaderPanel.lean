import GateTetraReaderWeight
import GateTetraReaderBlock
import GateTetraReaderLaw

/-!
# A physical circuit attaining the list bound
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

/-- Read any remaining subset in sequence. The initial register is allowed
to carry the probability of a path through all earlier measurements. -/
theorem read_subset (S : Finset (Fin n)) (s : Stage (n:=n)) (a : Answers n)
    (ρ : RegisterLaw n Unit) (h : ∀ i ∈ S, s i = .fresh) :
    Lab n s ρ (remaining S a ρ) := by
  induction S using Finset.induction_on generalizing s a ρ with
  | empty =>
    rw [remaining_empty]
    exact Lab.finish a ρ
  | @insert i S hi ih =>
    rw [← collect_one S a ρ i hi]
    refine read_one i (h i (Finset.mem_insert_self _ _)) ρ _ ?_
    intro y
    apply ih
    intro j hj
    exact still_fresh (i:=i) (j:=j) (fun e => hi (e ▸ hj)) (h j (by simp [hj]))

theorem read_list (n : ℕ) : runLab (readerRecord n) := by
  let s : Stage (n:=n) := fun _ => .fresh
  let ρ : RegisterLaw n Unit := fun _ => 1
  let a : Answers n := fun _ => 0
  have pr : remaining Finset.univ a ρ = readerRecord n := by
    funext b g
    simp [remaining,readerRecord,ρ]
  rw [← pr]
  exact read_subset _ s a ρ (fun _ _ => rfl)

def recordedScores (n : ℕ) : Set ℝ := {x | ∃ p : Report n, runLab p ∧ x =
  boxRate p (fun j => choiOp (gate j)) (fun j => choiOp (gate j)) 0}

/-- The maximum over actual circuits, including circuits controlled by earlier
readouts. A two-qutrit experiment realizes it for every list length. -/
theorem physical_list_optimum (n : ℕ) :
    IsGreatest (recordedScores n) (optimum^n) := by
  refine ⟨⟨readerRecord n,read_list n,(reader_exact n).symm⟩,?_⟩
  rintro _ ⟨p,h,rfl⟩
  exact recorded_circuit h

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.read_subset
#print axioms QuantumLearning.GateTetra.read_list
#print axioms QuantumLearning.GateTetra.physical_list_optimum

