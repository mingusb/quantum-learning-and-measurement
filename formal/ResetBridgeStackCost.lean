import ResetBridgeStacks

/-!
# All orders have the same call budget and the same energy
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


open ResetInventory
namespace Tree
variable {m : Menu} {next : Fin m.L → Tree}
variable {γ : Angle} {t : Tree} {l : List ℕ} {N : ℕ}


lemma repeated_width (ha : ∀ i, m.γ i = γ) (j : Fin m.L) :
    width m.γ j.succ = ((j.val:ℝ)+1) * γ.θ := by
  have hh (i) : (m.γ i).θ = γ.θ := by rw [ha i]
  simp only [width,past_succ,hh,Finset.sum_const,Fin.card_Iic,nsmul_eq_mul,Nat.cast_add_one]

theorem Stack.prices (h : Stack γ t l) :
    t.budget = l.sum ∧ t.energy = γ.θ^2 * (squares l : ℝ) := by
  induction h with
  | done => simp [budget,Tree.energy,squares]
  | @node m next l hg ha _ _ _ ih =>
    constructor
    · obtain ⟨i,hi,he⟩ := (budget_max m next).1
      have hh := (List.perm_cons_erase ((ha i).mp hi)).sum_eq
      rw [he,(ih i hi).1,hh]
      simp
    · obtain ⟨i,hi,he⟩ := (energy_max m next).1
      have hh := ((List.perm_cons_erase ((ha i).mp hi)).map (fun j => j^2)).sum_eq
      rw [he,(ih i hi).2,repeated_width hg]
      unfold squares
      rw [hh,List.map_cons,List.sum_cons]
      push_cast
      ring

theorem Stack.counts (h : Stack γ t l) : t.budget = l.sum := h.prices.1

theorem Stack.energy (h : Stack γ t l) : t.energy = γ.θ^2 * (squares l : ℝ) :=
  h.prices.2

theorem ignore_calls (t : Tree) (a d : Bool) (G : Gram) : G.score 1 ≤ t.value a d G := by
  refine le_trans ?_ (t.stopping a d G)
  rw [declared]
  exact G.score_anti t.overlap_minimum.2.1 t.overlap_minimum.2.2

end Tree
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Tree.Stack.prices
#print axioms QuantumLearning.GatePair.Tree.ignore_calls
