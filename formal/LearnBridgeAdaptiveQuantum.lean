import LearnBridgeTrajectoryLaw
import LearnBridgeMeshEquivalence

/-!
# Adaptive settings, common randomization and history-specific trajectory laws
-/

open MeasureTheory Finset Filter ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace QuantumLearning.Calibration

universe u v w
variable {X : Type u} {H : Type v} {Y : Type w} [MeasurableSpace H] [MeasurableSpace Y]
  {μ : X → Measure H}

inductive Protocol (X : Type u) : {H : Type} → [MeasurableSpace H] → (X → Measure H) → Prop
  | start {H : Type} [MeasurableSpace H] (ν : Measure H) [IsProbabilityMeasure ν] :
      Protocol X (fun _ => ν)
  | finite {H : Type} [MeasurableSpace H] [Finite H] [MeasurableSingletonClass H]
      (ν : X → Measure H) [∀ x, IsProbabilityMeasure (ν x)] : Protocol X ν
  | random {H Y : Type} [MeasurableSpace H] [MeasurableSpace Y] {ν : X → Measure H}
      (old : Protocol X ν) (K : Kernel H Y) [IsMarkovKernel K] :
      Protocol X (fun x => K ∘ₘ ν x)
  | trial {H Y : Type} [MeasurableSpace H] [MeasurableSpace Y] {ν : X → Measure H}
      (old : Protocol X ν) (K : X → Kernel H Y) [∀ x, IsMarkovKernel (K x)]
      (conditional : ∀ t, TrajectoryLaw.{u,0,w} (fun x => K x t)) :
      Protocol X (fun x => K x ∘ₘ ν x)

def protocols (X : Type u) : Rule.{u,0} X := fun {_} [_] ν => Protocol.{u,w} X ν

theorem protocol_regular (X : Type u) : Regular (protocols.{u,w} X) := by
  intro H _ ν h
  change Protocol.{u,w} X ν at h
  induction h with
  | start ν => exact Adaptive.single (Dominated.common _)
  | finite ν => exact Adaptive.single Dominated.finite
  | random old K ih => exact ih.next (fun _ => K) (fun t => Dominated.common _)
  | trial old K hc ih => exact ih.next K (fun t => (hc t).dominated)

theorem protocol_includes {S : Type*} (p : S → X → Set.Icc (0:ℝ) 1) :
    Includes (protocols.{u,w} X) p :=
  fun _ _ _ => Protocol.finite _

theorem regular_of_protocols {P : Rule.{u,0} X}
    (h : ∀ {Y : Type} [MeasurableSpace Y] {ν : X → Measure Y},
      P ν → Protocol.{u,w} X ν) : Regular P :=
  by
    intro Y _ ν hν
    exact (protocol_regular.{u,w} X) (h hν)

#print axioms protocol_regular
#print axioms protocol_includes
#print axioms regular_of_protocols

end QuantumLearning.Calibration
