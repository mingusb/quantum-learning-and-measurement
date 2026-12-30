import GateTetraLab

/-!
# One tester represents every input assignment for an adaptive laboratory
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

def runLab (p : Report n) : Prop :=
  Lab n (fun _ => .fresh) (fun _ => (1 : Mat Unit)) p

lemma initial_bulk (b : Slots n) :
    (1 : Mat Unit) = bulk b (fun _ => .fresh) (rootWire n) := by
  ext u v
  cases u
  cases v
  simp [bulk,Matrix.mul_apply,rootWire,slotLog,logbook_empty]

theorem lab_tester {p : Report n} (h : runLab p) :
    ∃ E : Panel n, admissibleOn memory E ∧ ∀ b, legalSlots b →
      ∀ g, (E g * Stream.tensor (productCalls b)).trace = p b g := by
  obtain ⟨E,hE,ha⟩ := lab_rule h (rootWire n) initial_bulk
  exact ⟨E,all_orders hE,ha⟩

def boxInputs (A B : Label → Mat Port) (k : Answers n) : Slots n :=
  fun i turn => if turn then B (k i) else A (k i)

def boxRate (p : Report n) (A B : Label → Mat Port) (m : ℕ) :=
  ∑ g : Answers n, ∑ k : Answers n, (if errors g k ≤ m then (1:ℝ) else 0) *
    ((p (boxInputs A B k) g).re / 4^n)

lemma boxes_valid {A B : Label → Mat Port} (hA : ∀ j, Channel (A j))
    (hB : ∀ j, Channel (B j)) (k : Answers n) : legalSlots (boxInputs A B k) := by
  intro i turn
  cases turn
  · exact hA _
  · exact hB _

theorem lab_law {p : Report n} (h : runLab p) :
    ∃ E : Panel n, admissibleOn memory E ∧
      ∀ A B : Label → Mat Port, (∀ j, Channel (A j)) → (∀ j, Channel (B j)) →
        ∀ m, boxRate p A B m = pass (fun j => A j ⊗ₖ B j) E m := by
  obtain ⟨E,hE,he⟩ := lab_tester h
  refine ⟨E,hE,fun A B hA hB m => ?_⟩
  unfold boxRate pass expected prob
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← he _ (boxes_valid hA hB k) g]
  rfl

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.initial_bulk
#print axioms QuantumLearning.GateTetra.lab_tester
#print axioms QuantumLearning.GateTetra.boxes_valid
#print axioms QuantumLearning.GateTetra.lab_law

