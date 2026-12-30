import LearnBridgePolicyDistance

/-!
# No shared bound on the accessible dimension is required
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

def finite : Set Trial := {S | FiniteDimensional ℂ S.H}

theorem rack_dimension {l r : ℝ} (L : Plan l r) (imag : Bool) :
    FiniteDimensional ℂ (L.purify imag).H := by
  induction L with
  | finish _ =>
    change FiniteDimensional ℂ ℂ
    infer_instance
  | step _ _ _ _ _ tail ih =>
    change FiniteDimensional ℂ (Q (tail.purify imag).H)
    infer_instance

theorem finite_includes (T : ℝ) : SpinComplete T finite :=
  fun L imag => rack_dimension L imag

def metric (T : ℝ) (U V : Device.{u} a) := distinguish T finite U V

theorem metric_operational (ha : 0 < a) (hT : 0 ≤ T) :
    Operational T (a := a) (metric.{u} T) :=
  operational ha hT (finite_includes T)

theorem metric_inverse (ha : 0 < a) (hT : 0 < T) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ U V : Device.{u} a, bitDist T U V ≤ δ →
      bitDist T U V ≤ metric T U V ∧ metric T U V ≤ modulus δ := by
  filter_upwards [uniform_inverse.{u} ha hT] with δ h
  intro U V hb
  have hh := metric_operational.{u} ha hT.le
  exact ⟨hh.lower U V,h U V _ hb (hh.truncation ha hT.le U V)⟩

theorem metric_zero (ha : 0 < a) (hT : 0 < T) :
    metric T U V = 0 ↔ bitDist T U V = 0 :=
  (metric_operational ha hT.le).zero ha hT

#print axioms rack_dimension
#print axioms metric_operational
#print axioms metric_inverse
#print axioms metric_zero

end Policy
end QuantumLearning.Control
