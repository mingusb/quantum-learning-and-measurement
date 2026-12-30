import StopBridgeObservationEnvelope
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory
open QuantumLearning.CombFactor hiding Register
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}



open QuantumLearning.Reset.Reuse

namespace Observations
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {r₀ : ℕ} {M : Mat (Slots n D)} {E : Ω → Mat (Slots n D)}
  {V U : Mat D} {J : Mat (Slots n D)}

def Positive (μ : Measure Ω) (E : Ω → Mat (Slots n D)) :=
  Integrable E μ ∧ ∀ᵐ y ∂μ, (E y).PosSemidef

def agreement (μ : Measure Ω) (E : Ω → Mat (Slots n D)) (U V : Mat D) :=
  ∫ y, √(probability n U (E y)) * √(probability n V (E y)) ∂μ

theorem arithmetic (hx : 0 ≤ r) (hy : 0 ≤ t) : √r * √t ≤ (r + t) / 2 := by
  nlinarith only [sq_nonneg (√r - √t),Real.sq_sqrt hx,Real.sq_sqrt hy]

namespace Positive
variable (he : Positive μ E)
include he

theorem total : (∫ y, E y ∂μ).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (integral_nonneg_of_ae (he.2.mono fun _ h => h.nonneg))

theorem integrable (U : Mat D) : Integrable (fun y => probability n U (E y)) μ :=
  (probability n U).integrable_comp he.1

theorem mean (U : Mat D) :
    (∫ y, probability n U (E y) ∂μ) = probability n U (∫ y, E y ∂μ) :=
  (probability n U).integral_comp_comm he.1

theorem common (U V : Mat D) :
    Integrable (fun y => √(probability n U (E y)) * √(probability n V (E y))) μ := by
  have hu := he.integrable U
  have hv := he.integrable V
  apply ((hu.add hv).div_const 2).mono'
    (hu.aemeasurable.sqrt.mul hv.aemeasurable.sqrt).aestronglyMeasurable
  exact he.2.mono fun y hy => by
    simp only [Pi.mul_apply,Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]
    exact arithmetic (positive hy U) (positive hy V)

theorem lower (U V : Mat D) :
    ‖cross n U V (∫ y, E y ∂μ)‖ ≤ agreement μ E U V := by
  rw [← (cross n U V).integral_comp_comm he.1]
  exact norm_integral_le_of_norm_le (he.common U V) (he.2.mono fun _ hy => root hy U V)

#print axioms total
#print axioms common
#print axioms lower
end Positive
end Observations
end Phase.Certification.Integrated
