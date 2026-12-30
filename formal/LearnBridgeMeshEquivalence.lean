import LearnBridgeMeshCompact
import LearnBridgeCalibrationClass

/-!
# The five continuous calibration conditions under operational comparisons
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
variable {M : X → Device.{u} a} {d : X → X → ℝ}
  {K : Letters q} {J : Letters p}

variable {e : ℕ → X → ℝ} {m : ℕ}

theorem continuous_control [Nonempty X] {P : Rule.{_,0} X} (ha : 0 < a) (hT : 0 < T)
    (h : Comparison T M d) (hl : LowerAverages hT M e) (hu : UpperAverages hT M e)
    (hs : ∀ x y, d x y = d y x) (ht : ∀ x y z, d x z ≤ d x y + d y z)
    (hp : Includes P (binary T M)) (hr : Regular P) :
    (UniformCalibration P d ↔ Covered d) ∧
      (Covered d ↔ CompactMoments ha T M) ∧
      (CompactMoments ha T M ↔ DyadicSmall e) ∧
      (DyadicSmall e ↔ Calibrates (binary T M) d) := by
  obtain ⟨h₁,h₂,_,h₃⟩ := mesh_equivalences ha hT h hl hu
  exact ⟨⟨fun hc => uniform_necessary hc hr hs ht, fun hc => hp.sufficient (h₃.mpr hc)⟩,
    h₁,h₂,(h₂.symm.trans h₁.symm).trans h₃.symm⟩

#print axioms continuous_control

end QuantumLearning.Control
