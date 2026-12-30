import LearnBridgeDarkUniform

/-!
# Simultaneous binary tests on arbitrary finite index sets
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

namespace Fleet

open Info ProductTest Samples
open scoped Classical

variable {Z X Y W A I J O : Type} {S : Menu Z} {k r m N : ℕ}

structure Schedule (S : Menu Z) where
  index : Type
  finite : Fintype index
  law : index → Z → Law Bool
  allowed : ∀ i, S Bool (law i)

attribute [instance] Schedule.finite

namespace Schedule
variable (D E : Schedule S)

abbrev Record := D.index → Bool
def count := Fintype.card D.index

def run (z : Z) : Law D.Record :=
  independent (Y := fun _ : D.index => Bool) (fun i => D.law i z)

def pair : Schedule S where
  index := D.index ⊕ E.index
  finite := inferInstance
  law := Sum.elim D.law E.law
  allowed := Sum.rec D.allowed E.allowed

theorem pair_count : (D.pair E).count = D.count + E.count :=
  Fintype.card_sum

def undouble : (D.pair E).Record ≃ D.Record × E.Record :=
  Equiv.sumArrowEquivProdArrow D.index E.index Bool

theorem pair_run (z : Z) (f : D.Record → E.Record → ℝ) :
    ((D.pair E).run z).avg
      (fun w => f (D.undouble E w).1 (D.undouble E w).2) =
      (D.run z).avg fun y => (E.run z).avg (f y) := by
  rw [Law.avg,← Equiv.sum_comp (D.undouble E).symm,Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply,Law.avg,mul_sum,← mul_assoc]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  congr 1
  exact Fintype.prod_sum_type (fun i => ((D.pair E).law i z).p
    ((D.undouble E).symm (x,y) i))

def number : D.index ≃ Fin D.count := Fintype.equivFin _

def batch : Batch S D.count where
  Ω := fun _ => Bool
  finite := fun _ => inferInstance
  law := fun i => D.law (D.number.symm i)
  allowed := fun i => D.allowed (D.number.symm i)

def convertRecord : D.batch.Record ≃ D.Record :=
  D.number.symm.arrowCongr (Equiv.refl Bool)

theorem batch_run (z : Z) (f : D.Record → ℝ) :
    (D.batch.run z).avg (fun w => f (D.convertRecord w)) = (D.run z).avg f := by
  rw [Law.avg,Law.avg,← Equiv.sum_comp D.convertRecord]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  refine Eq.trans ?_ (D.number.symm.prod_comp (fun i => (D.law i z).p (D.convertRecord w i)))
  refine prod_congr (s₁ := univ (α := Fin D.count)) rfl fun i _ => ?_
  change (D.law (D.number.symm i) z).p (w i) =
    (D.law (D.number.symm i) z).p (w (D.number (D.number.symm i)))
  rw [Equiv.apply_symm_apply]

#print axioms pair_run
#print axioms batch_run

end Schedule
end Fleet
end QuantumLearning.Stationary
