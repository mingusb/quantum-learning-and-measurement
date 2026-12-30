import LearnBridgeProductSharp

/-! A finite signed-translation chain with two factors, and a violation of a
linear bound on the same family. -/

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section
namespace QuantumLearning.PaperWitness.Products

open ProductTest ProductTest.Sharp

abbrev I := Fin 2

theorem bounded :
    0 < oneNorm (law I 2) (table I 2) ∧
    oneNorm (law I 2) (table I 2) ≤ Real.sqrt (squareMean (law I 2) (table I 2)) ∧
    Real.sqrt (squareMean (law I 2) (table I 2)) ≤ rate 2 (iota (law I 2) (table I 2)) := by
  have h : Contracts (chain I 2) := fun _ x => shift_bound x
  have m : pointwise (chain I 2) := fun _ _ => (measurable_of_countable _).stronglyMeasurable
  have hp : ∀ i, IsProbabilityMeasure (law I 2 i) := by intro i; unfold law; infer_instance
  refine ⟨?_,ProductTest.product (law I 2) (by decide) h m final_one.le initial_one.le⟩
  rw [table_one]
  exact level_pos

theorem sharp :
    ∃ k : ℕ, let J := Fin (k+1);
      2 * iota (law J 2) (table J 2) < oneNorm (law J 2) (table J 2) ∧
      Real.sqrt (squareMean (law J 2) (table J 2)) ≤ rate 2 (iota (law J 2) (table J 2)) := by
  obtain ⟨k,h,m,v,w,hx⟩ := Sharp.sharp (n := 2) (α := 1) (C := 2)
    (by decide) (by norm_num) (by norm_num)
  have hp : ∀ i, IsProbabilityMeasure (law (Fin (k+1)) 2 i) := by
    intro i
    unfold law
    infer_instance
  rw [Real.rpow_one] at hx
  exact ⟨k,hx,(ProductTest.product (law (Fin (k+1)) 2) (by decide) h m v.le w.le).2⟩

#print axioms bounded
#print axioms sharp

end QuantumLearning.PaperWitness.Products
