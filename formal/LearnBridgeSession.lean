import LearnBridgeSessionMap

/-!
# Adaptive experiments built from actual Pauli drives, instruments and fresh exposures
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Spin
namespace Actual
open Probe (Op)
open Setting (send)
open Joint (atom atom_norm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a T b l r t : ℝ}

open Feedback (Instrument outgoing)
open Cq (Post)
open Readout (Detector)
open ProbabilityTheory
universe u
variable {Z : Type*} {M : Z → Device.{u} a} {d n : ℕ}
    {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I : Type} [Fintype I] [DecidableEq I]
    {P : Z → Cq.State Ω I} {μ : Z → Measure Ω}
    [FiniteDimensional ℂ H] {v : ∀ x, Joint (M x).E (Q H)}
variable (x y z : Z)

open Calibration

inductive Session (T : ℝ) (M : Z → Device.{u} a) :
    {Y : Type} → [MeasurableSpace Y] → (Z → Measure Y) → Prop
  | start {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] :
      Session T M (fun _ => ν)
  | observe {Y : Type} [MeasurableSpace Y] {ν : Z → Measure Y} (h : Observed T M ν) :
      Session T M ν
  | randomize {H Y : Type} [MeasurableSpace H] [MeasurableSpace Y]
      {ν : Z → Measure H} (old : Session T M ν)
      (K : Kernel H Y) [IsMarkovKernel K] :
      Session T M (fun x => K ∘ₘ ν x)
  | adaptive {H Y : Type} [MeasurableSpace H] [MeasurableSpace Y]
      {ν : Z → Measure H} (old : Session T M ν)
      (K : Z → Kernel H Y) [∀ x, IsMarkovKernel (K x)]
      (h : ∀ t, Observed T M (fun x => K x t)) :
      Session T M (fun x => K x ∘ₘ ν x)

def experiments (T : ℝ) (M : Z → Device.{u} a) : Rule.{_,0} Z :=
  fun {_} [_] ν => Session T M ν

theorem Session.enlarge (h : Session T M μ) : Feedback.Interactive T M μ := by
  induction h with
  | start ν => exact .start ν
  | observe h => exact .observe h.enlarge
  | randomize old K ih => exact .randomize ih K
  | adaptive old K h ih => exact .adaptive ih K (fun t => (h t).enlarge)

theorem Session.probability (h : Session T M μ) (x : Z) : IsProbabilityMeasure (μ x) := by
  induction h with
  | start ν => infer_instance
  | observe h => exact h.enlarge.probability x
  | randomize old K ih => infer_instance
  | adaptive old K h ih => infer_instance

theorem Session.relabel (h : Session T M μ) {f : Ω → Y} (hf : Measurable f) :
    Session T M (fun x => (μ x).map f) := by
  simp_rw [← Measure.bind_dirac_eq_map _ hf]
  exact .randomize h (Kernel.deterministic f hf)

theorem refines (T : ℝ) (M : Z → Device.{u} a) : Refines (experiments T M) T M :=
  fun {_} [_] {_} h => Session.enlarge h

#print axioms Session.relabel
#print axioms refines

end Actual
end Spin
end QuantumLearning.Control
