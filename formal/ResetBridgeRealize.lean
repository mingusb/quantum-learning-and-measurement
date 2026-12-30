import ResetBridgePhaseGate

/-!
# Realizing angle trees by actual diagonal qubit gates
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


def Menu.laboratory (m : Menu) : Bench where
  L := m.L
  n := fun _ => Bool
  fin := fun _ => inferInstance
  dec := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  gates := fun i => Gate.qubitPhase (m.γ i)
  allowed := m.allowed
  available := m.available

def Tree.laboratory : Tree → Setup
  | .done => .done
  | .node m next => .node m.laboratory (fun i => (next i).laboratory)

theorem Tree.laboratory_tree (t : Tree) : t.laboratory.tree = t := by
  induction t with
  | done => rfl
  | node m next ih =>
    have hg : (fun i => (Gate.qubitPhase (m.γ i)).angle) = m.γ :=
      funext fun i => Gate.phase_angle _
    change Tree.node ⟨m.L,fun i => (Gate.qubitPhase (m.γ i)).angle,m.allowed,m.available⟩
      (fun i => (next i).laboratory.tree) = _
    rw [hg,funext ih]

inductive Setup.Repeated (γ : Angle) : Setup → Prop where
  | done : Repeated γ .done
  | node {m : Menu} {next : Fin m.L → Setup}
      (h : ∀ i, m.laboratory.gates i = Gate.qubitPhase γ)
      (children : ∀ i, Repeated γ (next i)) :
      Repeated γ (.node m.laboratory next)

theorem Tree.Stack.repeated {γ : Angle} {t : Tree} {l : List ℕ} (h : t.Stack γ l) :
    Setup.Repeated γ t.laboratory := by
  classical
  induction h with
  | done => exact .done
  | @node m next l hg _ _ _ he ih =>
    refine Setup.Repeated.node (m := m) (next := fun i => (next i).laboratory) ?_ ?_
    · intro i
      change Gate.qubitPhase (m.γ i) = Gate.qubitPhase γ
      rw [hg i]
    · intro i
      by_cases hi : m.allowed i
      · exact ih i hi
      · rw [he i hi]
        exact .done

theorem Tree.laboratory_optimal (t : Tree) (a d : Bool) (G : Gram) :
    IsGreatest {v | Setup.general a d t.laboratory G v} (t.value a d G) ∧
      IsGreatest {v | Setup.qubits a d t.laboratory G v} (t.value a d G) := by
  simpa only [t.laboratory_tree] using t.laboratory.optimal a d G

end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Tree.laboratory_tree
#print axioms QuantumLearning.GatePair.Tree.Stack.repeated
#print axioms QuantumLearning.GatePair.Tree.laboratory_optimal
