import LearnBridgeSeqSession
import LearnBridgeSeqObstruction

/-!
# The necessity direction via common subsequences and convergence of adaptive transcript laws
-/

open MeasureTheory Filter Finset
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Subsequence
open Calibration.Subsequence Mesh
open scoped Classical
universe u
variable {T a : ℝ} {p q : ℕ} {X : Type*} {M : X → Device.{u} a} {z : ℕ → X}

open Calibration Spin.Actual

theorem compact (ha : 0 < a) (ht : 0 ≤ T) (M : X → Device.{u} a) :
    CompactLaws (experiments T M) := by
  intro z
  obtain ⟨φ,hφ,hm⟩ := extract T ha M z
  exact ⟨φ,hφ,fun _ _ _ h => hm.session ha ht h⟩

theorem necessary (ha : 0 < a) (ht : 0 ≤ T) (M : X → Device.{u} a)
    (h : UniformCalibration (experiments T M)
      (fun x y => Spin.Actual.distance T id (M x) (M y))) :
    Covered (fun x y => Spin.Actual.distance T id (M x) (M y)) := by
  have hd := Spin.Actual.operational.{u} ha ht
  exact (compact ha ht M).necessary h (fun _ _ => hd.symm _ _)
    (fun _ _ _ => hd.triangle _ _ _)

#print axioms QuantumLearning.Control.Subsequence.necessary

end Subsequence
end QuantumLearning.Control
