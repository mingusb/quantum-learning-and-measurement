import ResetBridgeSymmetricGate

/-!
# Realization with the same two phase gates throughout an entire tree
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


def Menu.signedBench (m : Menu) (γ : Angle) : Bench where
  L := m.L
  n := fun _ => Bool
  fin := fun _ => inferInstance
  dec := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  gates := fun _ => Gate.signed γ
  allowed := m.allowed
  available := m.available

namespace Tree
variable {γ : Angle} {t : Tree}

def signedLab (γ : Angle) : Tree → Setup
  | .done => .done
  | .node m next => .node (m.signedBench γ) (fun i => signedLab γ (next i))

inductive Uniform (γ : Angle) : Tree → Prop where
  | done : Uniform γ .done
  | node {m : Menu} {next : Fin m.L → Tree} (angles : ∀ i, m.γ i = γ)
      (children : ∀ i, Uniform γ (next i)) : Uniform γ (.node m next)

theorem Uniform.realize (h : Uniform γ t) : (signedLab γ t).tree = t := by
  induction h with
  | done => rfl
  | @node m next hg _ ih =>
    have he : (fun _ : Fin m.L => (Gate.signed γ).angle) = m.γ :=
      funext fun i => (Gate.signed_angle γ).trans (hg i).symm
    change Tree.node ⟨m.L,fun _ => (Gate.signed γ).angle,m.allowed,m.available⟩
      (fun i => (signedLab γ (next i)).tree) = _
    rw [he,funext ih]

theorem Uniform.delay (h : Uniform γ t) (n : ℕ) : Uniform γ (delay γ n t) := by
  cases n with
  | zero => exact h
  | succ n => exact .node (fun _ => rfl) (fun _ => h)

theorem Uniform.series (h : Uniform γ t) (l : List ℕ) : Uniform γ (series γ l t) := by
  induction l with
  | nil => exact h
  | cons n l ih => exact ih.delay n

theorem Uniform.chain (γ : Angle) (l : List ℕ) : Uniform γ (chain γ l) :=
  Uniform.done.series l

theorem Uniform.window {w : Window} {A B : Tree} (hw : w.γ = γ)
    (hA : Uniform γ A) (hB : Uniform γ B) : Uniform γ (w.tree A B) := by
  refine Uniform.node (m := w.menu) (next := w.next A B) (fun _ => hw) ?_
  intro i
  unfold Window.next
  split
  · exact hA
  · split
    · exact hB
    · exact .done

end Tree

namespace Gap.Check

lemma Row.uniform (r : Row) (h : r.w.γ = pulse) : Tree.Uniform pulse r.tree :=
  Tree.Uniform.window h (.chain _ _) (.chain _ _)

theorem exam_uniform : Tree.Uniform pulse exam := by
  apply Tree.Uniform.delay
  refine Tree.Uniform.window (w := parent) rfl ?_ ?_
  · apply Tree.Uniform.series
    exact Tree.Uniform.window (w := Three.window pulse) rfl
      ((rowL.uniform rfl).delay 2) ((rowH.uniform rfl).delay 1)
  · exact (rowC.uniform rfl).series _

def sixOrders := Tree.signedLab pulse exam
theorem sixOrders_tree : sixOrders.tree = exam := exam_uniform.realize

end Gap.Check
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Tree.Uniform.realize
#print axioms QuantumLearning.GatePair.Gap.Check.sixOrders_tree
