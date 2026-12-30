import ResetBridgeOrdering

/-!
# The complete set of orders in the 234-call experiment
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P : Gram} {γ : Angle} {t : Tree}


namespace Check


def schedule : List (List ℕ) :=
  [[23,1,4,5,1,2,65,9,38,86],
   [23,1,4,5,1,2,86,9,38,65],
   [23,1,4,5,2,1,9,38,65,86],
   [23,1,4,5,2,1,86,9,38,65],
   [23,5,1,4,1,2,38,9,65,86],
   [23,5,1,4,1,2,65,9,38,86]]

def stock : List ℕ := [1,1,2,4,5,9,23,38,65,86]

theorem Row.ordering (r : Row) (hl : ∀ n ∈ r.l, 0 < n) (hr : ∀ n ∈ r.r, 0 < n) :
    r.tree.Orders [r.w.J::r.l,r.w.L::r.r] :=
  Tree.Orders.choice r.w (.fixed pulse hl) (.fixed pulse hr)

theorem order_spec : sixOrders.tree.Orders schedule := by
  rw [sixOrders_tree]
  have hL := rowL.ordering (by simp [rowL]) (by simp [rowL])
  have hH := rowH.ordering (by simp [rowH]) (by simp [rowH])
  have hC := rowC.ordering (by simp [rowC]) (by simp [rowC])
  have hM := Tree.Orders.choice (Three.window pulse)
    (hL.delay pulse (by decide : 0 < 2)) (hH.delay pulse (by decide : 0 < 1))
  have hP := Tree.Orders.choice parent
    (hM.series pulse (l := [4,5]) (by simp)) (hC.series pulse (l := [1,4,1,2]) (by simp))
  exact hP.delay pulse (by decide : 0 < 23)

theorem order_count : schedule.length = 6 ∧ schedule.Nodup := by decide

theorem inventory (l : List ℕ) (hl : l ∈ sixOrders.tree.durations) : l.Perm stock := by
  have h : ∀ x ∈ schedule, x.Perm stock := by decide
  exact h l ((order_spec l).mp hl)

theorem exact_calls : Tree.exactCalls 234 sixOrders.tree := by
  intro l hl
  exact (inventory l hl).sum_eq.trans (by decide)

end Check
end Gap
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Gap.Check.order_spec
#print axioms QuantumLearning.GatePair.Gap.Check.order_count
#print axioms QuantumLearning.GatePair.Gap.Check.inventory
#print axioms QuantumLearning.GatePair.Gap.Check.exact_calls
