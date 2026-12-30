import OrderUniversal
import OrderRotatePins

/-! F43, S13. Choose the common first label before receiving any of the three settings. -/

open Matrix Phase Phase.ThreeCalls QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.PaperAudit.Middle.Orders

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat Triple}

theorem rotate_test (h : FullTest H) : FullTest (fun i => relabel3 (H i)) := by
  refine ⟨fun i => (h.1 i).submatrix permutePins, ?_⟩
  intro X Y Z hx hy hz
  have e : ∑ i, relabel3 (H i) = relabel3 (∑ i, H i) := by
    ext i j
    simp only [Matrix.sum_apply, relabel3, Matrix.submatrix_apply]
  rw [e, whole_rotate]
  exact h.2 _ _ _ hy hz hx

/-- The channel arguments are in the order of the chosen physical circuit.
The right hand side is always in the original order of the tester. -/
theorem prescribed_first (h : FullTest H) (j : Fin 3) :
    ∃ (v w : PairIx → ℂ) (U V : Matrix Lab PairIx ℂ) (M : Ω → Mat ControlLab),
      Prepared (Sum.elim v w) ∧ Isometric U ∧ Isometric V ∧ Observable M ∧
      FullTest (fun i => (both_full v w U V)ᴴ * M i * both_full v w U V) ∧
      ∀ {l m n : Type} [Fintype l] [Fintype m] [Fintype n]
        {A : l → PathAmp} {B : m → PathAmp} {C : n → PathAmp} (z : Fin 3 → ℂ),
        Represents A (z j) → Represents B (z (j+1)) → Represents C (z (j+2)) → ∀ i,
          (M i * physical v w U V A B C).trace =
          (H i * tensor3 (ordinary (qubit (z 0))) (ordinary (qubit (z 1)))
                         (ordinary (qubit (z 2)))).trace := by
  fin_cases j
  · obtain ⟨v,w,U,V,M,hv,hu,hw,hm,ht,e⟩ := universal_two h
    exact ⟨v,w,U,V,M,hv,hu,hw,hm,ht, fun _ ha hb hc i => e ha hb hc i⟩
  · obtain ⟨v,w,U,V,M,hv,hu,hw,hm,ht,e⟩ := universal_two (rotate_test (rotate_test h))
    refine ⟨v,w,U,V,M,hv,hu,hw,hm,ht, ?_⟩
    intro l m n _ _ _ A B C z ha hb hc i
    rw [e ha hb hc i, whole_rotate, whole_rotate]
    rfl
  · obtain ⟨v,w,U,V,M,hv,hu,hw,hm,ht,e⟩ := universal_two (rotate_test h)
    refine ⟨v,w,U,V,M,hv,hu,hw,hm,ht, ?_⟩
    intro l m n _ _ _ A B C z ha hb hc i
    rw [e ha hb hc i, whole_rotate]
    rfl

#print axioms rotate_test
#print axioms prescribed_first

end QuantumLearning.PaperAudit.Middle.Orders
