import LearnBridgeSeqIntegrated
import LearnBridgeSeqOutput
import LearnBridgeSeqNecessary

/-!
# Subsequence convergence for all bounded Pauli outputs and adaptive calibration laws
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

open Cq.Subsequence (Integrated)
open Spin.Actual (Session Physical)

theorem fixed_policies (ha : 0 < a) (ht : 0 ≤ T) (M : X → Device.{u} a) (z : ℕ → X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Moments T M (z ∘ φ) ∧
      (∀ (Ω I : Type) [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
        (Q : X → Cq.State Ω I), Physical T M Q → Integrated (z ∘ φ) Q) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (μ : X → Measure Ω), Session T M μ →
        ∃ ν, IsProbabilityMeasure ν ∧ Converges (z ∘ φ) μ ν) := by
  obtain ⟨φ,hφ,hm,hu⟩ := universal ha ht M z
  refine ⟨φ,hφ,hm,fun Ω I _ _ _ Q h => ?_,hu⟩
  exact (hm.actual ha ht h).integrated h.enlarge.total

#print axioms fixed_policies

end Subsequence
end QuantumLearning.Control
