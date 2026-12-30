import StopBridgePoissonQuotient
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset InnerProductSpace
namespace Average
open Local

variable {X Y : Type} [MeasurableSpace X] [Fintype Y]
    {μ : Measure X} {A : Y → ℂ} {B : X → Y → ℂ → ℂ} {K α : ℝ}

def distance (A : Y → ℂ) (B : X → Y → ℂ → ℂ) (x : X) (z : ℂ) :=
  ∑ y, ‖B x y z - A y‖^2

def energy (A : Y → ℂ) (B : X → Y → ℂ → ℂ) (x : X) (z : ℂ) :=
  ∑ y, slopeEnergy (A y) (B x y) z

structure Assumptions (μ : Measure X) (A : Y → ℂ) (B : X → Y → ℂ → ℂ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  analytic : ∀ x y, Differentiable ℂ (B x y)
  measurable : ∀ y z, Measurable fun x => B x y z
  anchor : ∀ x y, B x y 1 = A y
  bound : ∀ z, ‖z‖ = 1 →
    ∫⁻ x, ENNReal.ofReal (distance A B x z) ∂μ ≤ ENNReal.ofReal (K * ‖z-1‖^2)

namespace Assumptions
variable (h : Assumptions μ A B K)
include h

theorem joint (y : Y) : Measurable fun p : X × ℂ => B p.1 y p.2 := by
  have hh := measurable_uncurry_of_continuous_of_measurable (u:=fun z x => B x y z)
    (fun x => (h.analytic x y).continuous) (h.measurable y)
  exact hh.comp measurable_swap

theorem substitute {T : Type*} [MeasurableSpace T] {x : T → X} {z : T → ℂ}
    (hx : Measurable x) (hz : Measurable z) (y : Y) : Measurable (fun t => B (x t) y (z t)) :=
  (h.joint y).comp (hx.prodMk hz)

theorem distance_measurable {T : Type*} [MeasurableSpace T] {x : T → X} {z : T → ℂ}
    (hx : Measurable x) (hz : Measurable z) : Measurable fun t => distance A B (x t) (z t) :=
  Finset.measurable_sum _ fun y _ =>
    (((h.substitute hx hz y).sub measurable_const).norm.pow_const (2:ℕ))

theorem quotient_measurable {T : Type*} [MeasurableSpace T] {x : T → X} {z : T → ℂ}
    (hx : Measurable x) (hz : Measurable z) (y : Y) :
    Measurable fun t => slopeEnergy (A y) (B (x t) y) (z t) :=
  ((((h.substitute hx hz y).sub measurable_const).norm.pow_const (2:ℕ)).div
    ((hz.sub measurable_const).norm.pow_const (2:ℕ))).ennreal_ofReal

theorem energy_measurable {T : Type*} [MeasurableSpace T] {x : T → X} {z : T → ℂ}
    (hx : Measurable x) (hz : Measurable z) : Measurable fun t => energy A B (x t) (z t) :=
  Finset.measurable_sum _ fun y _ => h.quotient_measurable hx hz y

#print axioms joint
#print axioms energy_measurable
end Assumptions
end Average
end Phase.Certification.Integrated
