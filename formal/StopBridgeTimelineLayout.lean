import StopBridgeGradientSide
import StopBridgeSublists
import StopBridgePhaseLaboratory
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge.Timeline
open StopHull StopTail Prices
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m n k i j : ℕ} {F : Set (List ℕ)} {t u : Tree} {d : Choices} {c : ℕ → Tree}
  {a : ℕ → Gate E} {v : E} {p q : ℕ → ℝ} {D : Finset ℕ}
def block (a : ℕ → Gate E) (k : ℕ) (d : Choices) : Block E :=
  ⟨d.count,d.pos,d.grid,fun j => a (k+j)⟩

def install (a : ℕ → Gate E) : Tree → ℕ → Layout E
  | .endRun,_ => .done
  | .node d c,k =>
    .node (block a k d) (fun i => install a (c (d.atIndex i)) (k + d.atIndex i))

theorem choices_ext {d e : Choices} (h : d.set = e.set) : d = e := by
  cases d
  cases e
  cases h
  rfl

theorem same (a : ℕ → Gate E) (h : t.allowed = u.allowed) : install a t = install a u := by
  induction t generalizing u with
  | endRun =>
    cases u with
    | endRun => rfl
    | node d c =>
      have hh : [] ∈ (Prices.Tree.node d c).allowed := by rw [← h]; simp [Tree.allowed]
      exact False.elim (Tree.nil_forbidden hh)
  | node d c ih =>
    cases u with
    | endRun =>
      have hh : [] ∈ (Prices.Tree.node d c).allowed := by rw [h]; simp [Tree.allowed]
      exact False.elim (Tree.nil_forbidden hh)
    | node e b =>
      have he := Tree.head_inclusion h.subset
      have hd := Tree.head_inclusion h.symm.subset
      have hh : e = d := choices_ext (Subset.antisymm hd.1 he.1)
      subst e
      funext k
      rw [install,install]
      apply congrArg (Layout.node (block a k d))
      funext i
      have hc := ih (d.atIndex i) (u:=b (d.atIndex i))
        (Set.Subset.antisymm (he.2 _ (d.mem i)) (hd.2 _ (d.mem i)))
      exact congrFun hc _

def policy (a : ℕ → Gate E) (k : ℕ) (h : Family m F) := install a h.realized.choose k

theorem policy_eq (a : ℕ → Gate E) (k : ℕ) (h : Family m F)
    (ht : t.allowed = F) : policy a k h = install a t k :=
  congrFun (same a (h.realized.choose_spec.trans ht.symm)) _

#print axioms same
#print axioms policy_eq
end QuantumLearning.StopBridge.Timeline
