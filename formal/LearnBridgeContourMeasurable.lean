import LearnBridgeContourGap

/-!
# Measurability of comparison and insertion on the contour
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]

structure Timer (ι Y : Type) [MeasurableSpace Y] where
  label : Tag ι
  date : Y → ℝ
  measurable : Measurable date

def Timer.read (a : Timer ι Y) (y : Y) : Stamp ι := ⟨a.label,a.date y⟩

def Timer.fixed (x : Stamp ι) : Timer ι Y := ⟨x.label,fun _ => x.date,measurable_const⟩

def Timer.pull (a : Timer ι Y) {u : Z → Y} (hu : Measurable u) : Timer ι Z :=
  ⟨a.label, a.date ∘ u,a.measurable.comp hu⟩

def read (l : List (Timer ι Y)) (y : Y) := l.map (fun a => a.read y)

theorem Timer.compare (a b : Timer ι Y) :
    MeasurableSet {y | a.read y ≤ b.read y} := by
  change MeasurableSet {y | (a.read y).key ≤ (b.read y).key}
  simp only [Stamp.key,Prod.Lex.toLex_le_toLex,Timer.read]
  have ha := (clock_continuous a.label).measurable.comp a.measurable
  have hb := (clock_continuous b.label).measurable.comp b.measurable
  by_cases h : number a.label ≤ number b.label
  · simp only [h,and_true]
    exact (measurableSet_lt ha hb).union (measurableSet_eq_fun ha hb)
  simp only [h,and_false,or_false]
  exact measurableSet_lt ha hb

theorem Timer.cut_measurable (a : Timer ι Y) (l : List (Stamp ι)) :
    Measurable (fun y => cut (a.read y) l) := by
  induction l with
  | nil => exact measurable_const
  | cons b l ih =>
    simp only [cut]
    exact Measurable.ite (a.compare (.fixed b)) measurable_const (ih.add_const 1)

def region (l : List (Stamp ι)) (a : Slot ι) (k : ℕ) :=
  time ∩ {t | cut (atTime a t) l = k}

theorem region_measurable (l : List (Stamp ι)) (a : Slot ι) (k : ℕ) :
    MeasurableSet (region l a k) :=
  measurableSet_Ico.inter (measurableSet_eq_fun
    ((Timer.mk (some a) id measurable_id).cut_measurable l) measurable_const)

#print axioms Timer.compare
#print axioms region_measurable

end Wick
end QuantumLearning.Stationary
