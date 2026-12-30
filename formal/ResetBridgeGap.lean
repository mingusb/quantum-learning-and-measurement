import ResetBridgeSixLists

/-!
# A qubit kept across a reset can strictly increase the optimal contrast

The lower bound only needs qubit operations. The upper bound applies
to arbitrary valid block tests with classical carry.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P : Gram} {γ : Angle} {t : Tree}


namespace Check


theorem six_order_values (r s : Bool) :
    8729029378/10000000000 < sixOrders.performance r true false ∧
    sixOrders.performance s false false ≤ 8728995/10000000 ∧
    34/10000000 < sixOrders.performance r true false - sixOrders.performance s false false := by
  simp only [Setup.performance_eq,sixOrders_tree]
  exact ⟨archive,classical,separation⟩

theorem physical_gap :
    ∃ v, sixOrders.qubits true false Tree.prior v ∧ 8729029378/10000000000 < v ∧
      ∀ w, sixOrders.general false false Tree.prior w →
        w ≤ 8728995/10000000 ∧ 34/10000000 < v-w := by
  have ht := (sixOrders.optimal true false Tree.prior).2.1
  have hu := (sixOrders.optimal false false Tree.prior).1.2
  rw [sixOrders_tree] at ht hu
  refine ⟨_,ht,archive,?_⟩
  intro w hw
  have h := hu hw
  exact ⟨h.trans classical,separation.trans_le (sub_le_sub_left h _)⟩

theorem six_order_experiment :
    pulse.θ = 2*Real.arctan (94/19575) ∧
    sixOrders.tree.Orders schedule ∧ schedule.Nodup ∧ schedule.length = 6 ∧
    (∀ l ∈ sixOrders.tree.durations, l.Perm stock) ∧
    Tree.exactCalls 234 sixOrders.tree ∧
    8729029378/10000000000 < sixOrders.performance true true false ∧
    sixOrders.performance false false false ≤ 8728995/10000000 ∧
    34/10000000 < sixOrders.performance true true false - sixOrders.performance false false false :=
  ⟨rfl,order_spec,order_count.2,order_count.1,inventory,exact_calls,six_order_values true false⟩

end Check
end Gap
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Gap.Check.physical_gap
#print axioms QuantumLearning.GatePair.Gap.Check.six_order_experiment
