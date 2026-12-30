import LearnBridgeRecordMeasure
import LearnBridgeRelativeCompact

/-!
# Metric quotient of a family with a common pseudodistance
-/

open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Calibration

structure Geometry (X : Type*) where
  d : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ d x y
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

namespace Geometry
variable {X : Type*} (g : Geometry X)

def ident : Setoid X where
  r x y := g.d x y = 0
  iseqv := ⟨g.self,fun {x y} h => (g.symm y x).trans h,fun {x y z} h k =>
    le_antisymm ((g.triangle x y z).trans_eq (by rw [h,k,zero_add])) (g.nonneg x z)⟩

def Point := Quotient g.ident

def model : X → g.Point := Quotient.mk g.ident

def select : g.Point → X := Quotient.out

theorem model_select (q : g.Point) : g.model (g.select q) = q :=
  Quotient.out_eq q

theorem model_eq {x y : X} : g.model x = g.model y ↔ g.d x y = 0 :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

theorem select_model (x : X) : g.d (g.select (g.model x)) x = 0 :=
  g.model_eq.mp (g.model_select _)

instance [Nonempty X] : Nonempty g.Point := Nonempty.map g.model ‹Nonempty X›

instance : MetricSpace g.Point where
  dist q r := g.d (g.select q) (g.select r)
  dist_self q := g.self _
  dist_comm q r := g.symm _ _
  dist_triangle q r t := g.triangle _ _ _
  eq_of_dist_eq_zero {q r} h := by
    simpa only [g.model_select] using (g.model_eq (x := g.select q) (y := g.select r)).mpr h

theorem dist_model (x y : X) : dist (g.model x) (g.model y) = g.d x y := by
  let x' := g.select (g.model x)
  let y' := g.select (g.model y)
  change g.d x' y' = g.d x y
  have hx : g.d x' x = 0 := g.select_model x
  have hy : g.d y' y = 0 := g.select_model y
  have h₁ := g.triangle x' x y'
  have h₂ := g.triangle x y y'
  have h₃ := g.triangle x x' y
  have h₄ := g.triangle x' y' y
  rw [g.symm y y'] at h₂
  rw [g.symm x x'] at h₃
  linarith

theorem covered : Covered g.d ↔ TotallyBounded (Set.univ : Set g.Point) := by
  have h : Set.range g.model = Set.univ :=
    Set.eq_univ_of_forall fun q => ⟨g.select q,g.model_select q⟩
  simpa only [g.dist_model,h] using covered_iff_totallyBounded g.model

#print axioms dist_model
#print axioms covered

end Geometry
end QuantumLearning.Calibration
