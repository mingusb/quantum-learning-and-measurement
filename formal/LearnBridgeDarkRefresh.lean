import LearnBridgeDarkShared

/-!
# Refreshing any coordinate in a finite independent record
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

namespace Fleet

open Info ProductTest Samples
open scoped Classical

variable {Z X Y W A I J O : Type} {S : Menu Z} {k r m N : ℕ}
variable [Fintype I] [DecidableEq I] {U V : I → Type} [∀ i, Fintype (U i)]
open Function

theorem weight_update (P : ∀ i, Law (U i)) (i : I) (x : U i) (w : ∀ j, U j) :
    (P i).p x * (independent P).p w =
      (P i).p (w i) * (independent P).p (update w i x) := by
  dsimp only [independent]
  rw [← mul_prod_erase _ (fun j => (P j).p (w j)) (mem_univ i),
      ← mul_prod_erase _ (fun j => (P j).p (update w i x j)) (mem_univ i),update_self,
      mul_left_comm]
  congr 2
  exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

theorem refresh (P : ∀ i, Law (U i)) (i : I) (f : (∀ j, U j) → ℝ) :
    ((P i).avg fun x => (independent P).avg fun w => f (update w i x)) =
      (independent P).avg f := by
  let swap := fun y : (U i) × (∀ j, U j) => (y.2 i,update y.2 i y.1)
  have hs : Involutive swap := by
    rintro ⟨x,w⟩
    simp only [swap,update_self,update_idem,update_eq_self]
  let g := fun y : (U i) × (∀ j, U j) =>
    (P i).p y.1 * (independent P).p y.2 * f y.2
  have he := Equiv.sum_comp (hs.toPerm swap) g
  change ∑ y, g (swap y) = ∑ y, g y at he
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  refine Eq.trans ?_ (he.trans ?_)
  · simp only [Law.avg,mul_sum,← mul_assoc,g,swap,← weight_update]
  refine Eq.trans ?_ (Law.const (P i) ((independent P).avg f))
  simp only [Law.avg,mul_sum,← mul_assoc,g]

theorem refresh_if (P : ∀ i, Law (U i)) (i : I) (f : (∀ j, U j) → ℝ)
    (g : U i → (∀ j, U j) → ℝ)
    (he : ∀ x w, g x w = f (update w i x)) :
    ((P i).avg fun x => (independent P).avg (g x)) = (independent P).avg f := by
  refine Eq.trans ?_ (refresh P i f)
  exact Law.avg_congr _ fun x => Law.avg_congr _ (he x)

#print axioms refresh
#print axioms refresh_if

end Fleet
end QuantumLearning.Stationary
