import StopBridgeIntervalAverage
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

def lifted (B : X → Y → ℂ → ℂ) (α : ℝ) (x : X) (y : Y) (w : ℂ) :=
  B x y (phase α w)

def information (A : Y → ℂ) (B : X → Y → ℂ → ℂ) (α : ℝ) (x : X) (w : ℂ) :=
  divergence (squareLaw A) (altLaw B x (phase α w))

def derivativeCost (A : Y → ℂ) (B : X → Y → ℂ → ℂ) (α : ℝ) (x : X) :=
  quotient A (lifted B α x)

def errorCost (A : Y → ℂ) (B : X → Y → ℂ → ℂ) (α : ℝ) (x : X) :=
  deviation A (lifted B α x)

namespace Assumptions
variable (h : Assumptions μ A B K)
include h

theorem lifted_continuous (α : ℝ) (x : X) (y : Y) : Continuous (lifted B α x y) :=
  (h.analytic x y).continuous.comp (phase_continuous _)

theorem lifted_analytic (α : ℝ) (x : X) (y : Y) :
    AnalyticOnNhd ℂ (lifted B α x y) halfDisk :=
  fun w _ => ((h.analytic x y).analyticAt _).comp (phase_analytic α w)

theorem information_measurable (α : ℝ) :
    Measurable (Function.uncurry (information A B α)) :=
  divergence_measurable (p:=fun _ => squareLaw A)
    (q:=fun p : X × ℂ => altLaw B p.1 (phase α p.2)) (fun _ => measurable_const)
    (fun y => (h.substitute measurable_fst ((phase_continuous α).measurable.comp
      measurable_snd) y).norm.pow_const (2:ℕ))

theorem derivative_measurable (α : ℝ) :
    Measurable (Function.uncurry (derivativeCost A B α)) :=
  ((h.distance_measurable (T:=X × ℂ) measurable_fst
    ((phase_continuous α).measurable.comp measurable_snd)).div
    (measurable_snd.norm.pow_const (2:ℕ))).ennreal_ofReal

theorem error_measurable (α : ℝ) :
    Measurable (Function.uncurry (errorCost A B α)) :=
  (h.distance_measurable (T:=X × ℂ) measurable_fst
    ((phase_continuous α).measurable.comp measurable_snd)).ennreal_ofReal

theorem lifted_local (α : ℝ) (x : X) :
    targetIntegral (information A B α x) ≤
      ENNReal.ofReal (128/3) * boundaryIntegral (derivativeCost A B α x) +
        targetIntegral (errorCost A B α x) :=
  vector_local (F:=lifted B α x) (A:=A) (h.lifted_analytic α x) (fun y => (h.lifted_continuous α x y).measurable)
    (fun y => by rw [lifted,phase_zero,h.anchor])

#print axioms information_measurable
#print axioms derivative_measurable
#print axioms lifted_local
end Assumptions
end Average
end Phase.Certification.Integrated
