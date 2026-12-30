import LearnBridgeIncomingNorm
import BlockCubature

/-!
# Stacked Kraus densities over an arbitrary outcome space

Only the effect must be integrable for the mass and quadrature arguments.
The continuation will separately specify its record kernel.
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe Setting Joint
open Readout Volterra
namespace Feedback

variable {Hout : Type*} [NormedAddCommGroup Hout] [InnerProductSpace ℂ Hout]
  [CompleteSpace H] [CompleteSpace G]
  {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

structure Instrument (ν : Measure Y) (H G : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] where
  stack : Y → H →L[ℂ] G
  integrable : Integrable (fun y => effect (stack y)) ν
  total : (∫ y, effect (stack y) ∂ν) = 1

namespace Instrument
variable (I : Instrument ν H G)

theorem mass_integrable (v : Joint E H) :
    Integrable (fun y => ‖send (I.stack y) v‖^2) ν := by
  simp_rw [← reduced_effect]
  exact (reduced v).integrable_comp I.integrable

theorem mass (v : Joint E H) :
    (∫ y, ‖send (I.stack y) v‖^2 ∂ν) = ‖v‖^2 := by
  simp_rw [← reduced_effect]
  rw [(reduced v).integral_comp_comm I.integrable,I.total,reduced_one]

theorem mass_nn (v : Joint E H) :
    (∫⁻ y, ENNReal.ofReal (‖send (I.stack y) v‖^2) ∂ν) = ENNReal.ofReal (‖v‖^2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (I.mass_integrable v)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _),I.mass]

variable [FiniteDimensional ℂ H]

def weight (y : Y) :=
  ∑ i, ‖I.stack y (stdOrthonormalBasis ℂ H i)‖^2

theorem weight_integrable : Integrable I.weight ν := by
  refine integrable_finsetSum _ fun i _ => ?_
  simp_rw [← state_effect]
  exact (state _).integrable_comp I.integrable

theorem le_weight (v : Joint E H) (y : Y) :
    ‖send (I.stack y) v‖^2 ≤ I.weight y * ‖v‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) ((send (I.stack y)).le_of_opNorm_le
    (send_le _) v) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (Detector.opNorm_trace _ _) (sq_nonneg _)

theorem quadrature [IsProbabilityMeasure ν] {ι : Type*} [Fintype ι]
    {q : Y → ι → ℝ} (hq : ∀ i, Integrable (fun y => q y i) ν) :
    ∃ (n : ℕ) (b : Fin n → Y) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) ∧
      ∑ i, w i • effect (I.stack (b i)) = (1:Op H) ∧
      ∀ i, ∑ j, w j * q (b j) i = ∫ y, q y i ∂ν := by
  have : FiniteDimensional ℝ (Op H) := FiniteDimensional.trans ℝ ℂ _
  obtain ⟨n,b,w,hw,he,h⟩ := Block.Cubature.simultaneous I.integrable hq
  exact ⟨n,b,w,hw,he.trans I.total,h⟩

#print axioms mass_nn
#print axioms le_weight
#print axioms quadrature

end Instrument
end Feedback
end QuantumLearning.Control
