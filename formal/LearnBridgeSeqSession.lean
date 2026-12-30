import LearnBridgeSeqObserved
import LearnBridgeSeqAdaptive
import LearnBridgeSession

/-!
# A single subsequence for every fixed finite adaptive calibration with real Pauli controls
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

open Spin.Actual
variable {Ω : Type} [MeasurableSpace Ω] {μ : X → Measure Ω}

theorem Moments.session (hm : Moments T M z) (ha : 0 < a) (ht : 0 ≤ T)
    (h : Session T M μ) : Variation z μ := by
  induction h with
  | start ν => exact Variation.same z ν
  | observe h => exact hm.observed ha ht h.enlarge
  | randomize old K ih =>
    have hp := old.probability
    exact ih.next (fun _ => K) (fun t => Variation.same z (K t))
  | adaptive old K h ih =>
    have hp := old.probability
    exact ih.next K (fun t => hm.observed ha ht (h t).enlarge)

theorem universal (ha : 0 < a) (ht : 0 ≤ T) (M : X → Device.{u} a) (z : ℕ → X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Moments T M (z ∘ φ) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : X → Measure Ω), Session T M μ →
        ∃ ν, IsProbabilityMeasure ν ∧ Converges (z ∘ φ) μ ν := by
  obtain ⟨φ,hφ,hm⟩ := extract T ha M z
  refine ⟨φ,hφ,hm,fun Ω _ μ h => ?_⟩
  have hp := h.probability
  have hv := hm.session ha ht h
  exact ⟨hv.law,hv.probability,hv.converges⟩

#print axioms Moments.session
#print axioms universal

end Subsequence
end QuantumLearning.Control
