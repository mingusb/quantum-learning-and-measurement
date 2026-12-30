import OrderUniversal
import OrderAllThree

/-! The attained three-call score is above the best fixed-last score.
Use the full tester attaining that score in the two-order construction. -/

open Matrix Phase Phase.Metrology Phase.ThreeCalls
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace QuantumLearning.PaperWitness.Orders

open CombFactor

set_option maxRecDepth 8000
set_option maxHeartbeats 2700000

theorem full_score :
    ∃ (m : ℕ) (H : Fin m → Mat Triple), FullTest H ∧
      oneFisher (fun i => cut (H i)) phaseState phaseDerivative = (jointJ : ℝ) ∧
      sSup (allValues noLast) < oneFisher (fun i => cut (H i)) phaseState phaseDerivative := by
  obtain ⟨E,hp,hs,he,hl⟩ := joint_lower
  have hw : oneFisher E phaseState phaseDerivative ∈ allValues (fun _ => True) := by
    rw [ordinary_values,two_values,joint_equal.1]
    exact ⟨8,E,hp,hs.symm ▸ joint_feasible,rfl⟩
  obtain ⟨m,H,h,_,e⟩ := hw
  exact ⟨m,H,h,e.symm.trans he,full_three_calls.2.1.2.trans
    ((show (2177869:ℝ)/1000000 < 109373/50000 by norm_num).trans (hl.trans_eq e))⟩

theorem two_order_test :
    ∃ (m : ℕ) (H : Fin m → Mat Triple), FullTest H ∧
      sSup (allValues noLast) < oneFisher (fun i => cut (H i)) phaseState phaseDerivative ∧
      ∃ (v w : PairIx → ℂ) (U V : Matrix Lab PairIx ℂ) (M : Fin m → Mat ControlLab),
        Prepared (Sum.elim v w) ∧ Isometric U ∧ Isometric V ∧ Observable M ∧
        FullTest (fun i => (both_full v w U V)ᴴ * M i * both_full v w U V) ∧
        ∀ {l a n : Type} [Fintype l] [Fintype a] [Fintype n]
          {A : l → PathAmp} {B : a → PathAmp} {C : n → PathAmp} {x y z : ℂ},
          Represents A x → Represents B y → Represents C z → ∀ i,
            (M i * physical v w U V A B C).trace =
            (H i * tensor3 (ordinary (qubit x)) (ordinary (qubit y)) (ordinary (qubit z))).trace := by
  obtain ⟨m,H,h,_,hs⟩ := full_score
  exact ⟨m,H,h,hs,universal_two h⟩

#print axioms full_score
#print axioms two_order_test

end QuantumLearning.PaperWitness.Orders
