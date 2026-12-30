import LearnBridgeFeedbackLaw

/-!
# Pairwise exact operational distance with intermediate Borel observations
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
variable {U V W : Device.{u} a} {M : X → Device.{u} a}
open Device
variable {D : Device.{u} a → Device.{u} a → ℝ}

namespace Feedback
open Policy

variable {P : Set Trial}

open ProbabilityTheory ProductTest Readout
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {μ : X → Measure Ω}

def eventDifferences (T : ℝ) (M : X → Device.{u} a) (x y : X) : Set ℝ :=
  insert 0 {d | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : X → Measure Ω) (s : Set Ω),
    Observed T M μ ∧ MeasurableSet s ∧ |(μ x).real s - (μ y).real s| = d}

theorem event_exact (ha : 0 < a) (hT : 0 ≤ T) (M : X → Device.{u} a) (x y : X) :
    eventDifferences T M x y = deviations T finite (M x) (M y) := by
  ext d
  constructor
  · rintro (rfl | ⟨Y,m,ν,s,ho,hs,rfl⟩)
    · exact Set.mem_insert _ _
    obtain ⟨A,hA,h⟩ := ho.finite (fun b : Bool => if b then x else y) ha.le hT hs
    exact Or.inr ⟨A,hA,by
      have hx : (ν x).real s = A.read T (M x).bath := h true
      have hy : (ν y).real s = A.read T (M y).bath := h false
      rw [hx,hy]⟩
  rintro (rfl | ⟨A,hA,rfl⟩)
  · exact Set.mem_insert _ _
  obtain ⟨ν,ho,h⟩ := observe_trial ha hT M hA
  exact Or.inr ⟨Bool,inferInstance,ν,{true},from_detector ha.le hT ho,measurableSet_singleton _,
    by rw [h x,h y]⟩

theorem event_metric (ha : 0 < a) (hT : 0 ≤ T) (M : X → Device.{u} a) (x y : X) :
    sSup (eventDifferences T M x y) = metric T (M x) (M y) := by
  rw [event_exact ha hT M]
  rfl

#print axioms event_metric

end Feedback
end QuantumLearning.Control
