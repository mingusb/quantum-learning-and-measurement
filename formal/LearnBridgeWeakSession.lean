import LearnBridgeWeakExposure
import LearnBridgeWeakQuantum
import LearnBridgeSeqAdaptive
import LearnBridgeLabSession

/-!
# One subsequence works simultaneously for the fixed Gaussian experiments
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Subsequence
open Calibration.Subsequence Wick
open scoped Classical
variable {X ι : Type} [Fintype ι] {M G B : ℝ}
  {D : X → Spectrum ι M} {z : ℕ → X} {k n : ℕ}

open Control.Cq.Subsequence (Integrated)
variable {Ω : Type} [MeasurableSpace Ω] {μ : X → Measure Ω}

theorem Kernels.session (hm : Kernels D z) (h : Lab.Session G D μ) : Variation z μ := by
  induction h with
  | start ν => exact Variation.same z ν
  | observe h => exact hm.recorded h.enlarge
  | randomize old K ih =>
    have hp := old.probability
    exact ih.next (fun _ => K) (fun t => Variation.same z (K t))
  | adaptive old K h ih =>
    have hp := old.probability
    exact ih.next K (fun t => hm.recorded (h t).enlarge)

theorem fixed_policies (D : X → Spectrum ι M) (z : ℕ → X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Kernels D (z ∘ φ) ∧
      (∀ (G : ℝ) (Ω I : Type) [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
        (Q : X → Control.Cq.State Ω I), Lab.Physical G D Q → Integrated (z ∘ φ) Q) ∧
      (∀ (G : ℝ) (Ω : Type) [MeasurableSpace Ω] (μ : X → Measure Ω), Lab.Session G D μ →
        ∃ ν, IsProbabilityMeasure ν ∧ Converges (z ∘ φ) μ ν) := by
  obtain ⟨φ,hφ,hm⟩ := extract D z
  refine ⟨φ,hφ,hm,fun _ _ _ _ _ _ _ h => hm.actual h,fun _ _ _ _ h => ?_⟩
  have hp := h.probability
  have hv := hm.session h
  exact ⟨hv.law,hv.probability,hv.converges⟩

#print axioms Kernels.session
#print axioms fixed_policies

end Subsequence
end QuantumLearning.Stationary
