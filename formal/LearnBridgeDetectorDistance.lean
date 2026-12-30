import LearnBridgeDetectorEffect

/-!
# Equality with the supremum over all final measurable observations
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

namespace Policy

variable {P : Set Trial}

open ProbabilityTheory ProductTest Readout
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {μ : X → Measure Ω}

theorem observe_trial (ha : 0 < a) (hT : 0 ≤ T) (M : X → Device.{u} a)
    {S : Trial} (hs : S ∈ finite) :
    ∃ μ : X → Measure Bool, Observed T M μ ∧
      ∀ x, (μ x).real {true} = S.read T (M x).bath := by
  have hf : FiniteDimensional ℂ S.H := hs
  have hc : CompleteSpace S.H := FiniteDimensional.completeSpace ℂ _
  let A := S.setting
  let D := binaryPOVM A
  let μ := fun x => D.experiment A.system T (M x).bath
  refine ⟨μ,⟨S.H,S.H,inferInstance,inferInstance,hc,hf,
    inferInstance,inferInstance,hc,A.system,D,fun _ => rfl⟩,?_⟩
  intro x
  rw [Measure.real]
  change (D.experiment _ _ _ _).toReal = A.born T (M x).bath
  rw [D.experiment_apply A.system ha.le hT _ (measurableSet_singleton true),
    ENNReal.toReal_ofReal ((D.event A.system _).born_nonneg _ _)]
  exact yes_born A _ ha hT

def eventDifferences (T : ℝ) (M : X → Device.{u} a) (x y : X) : Set ℝ :=
  insert 0 {d | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : X → Measure Ω) (s : Set Ω),
    Observed T M μ ∧ MeasurableSet s ∧ |(μ x).real s - (μ y).real s| = d}

theorem event_exact (ha : 0 < a) (hT : 0 ≤ T) (M : X → Device.{u} a) (x y : X) :
    eventDifferences T M x y = deviations T finite (M x) (M y) := by
  ext d
  constructor
  · rintro (rfl | ⟨Y,m,ν,s,ho,hs,rfl⟩)
    · exact Set.mem_insert _ _
    obtain ⟨A,hA,h⟩ := ho.binary ha hT hs
    exact Or.inr ⟨A,hA,by rw [h x,h y]⟩
  rintro (rfl | ⟨A,hA,rfl⟩)
  · exact Set.mem_insert _ _
  obtain ⟨ν,ho,h⟩ := observe_trial ha hT M hA
  exact Or.inr ⟨Bool,inferInstance,ν,{true},ho,measurableSet_singleton _,
    by rw [h x,h y]⟩

theorem event_metric (ha : 0 < a) (hT : 0 ≤ T) (M : X → Device.{u} a) (x y : X) :
    sSup (eventDifferences T M x y) = metric T (M x) (M y) := by
  rw [event_exact ha hT M]
  rfl

#print axioms observe_trial
#print axioms event_metric

end Policy
end QuantumLearning.Control
