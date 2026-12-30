import LearnBridgeSandwich

/-!
# The identity and linear coefficients of the Heisenberg sandwich
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x : ℝ} {m n k : ℕ}

variable {u v : ℕ → Op E} {D : Op E}

theorem sandwich_zero (hu : u 0 = 1) (hv : v 0 = 1) (X : Op E) :
    sandwich u v 0 X = X := by
  rw [sandwich, convolve_zero]
  change ContinuousLinearMap.adjoint (u 0) * (X * v 0) = _
  rw [hu, hv, mul_one, ContinuousLinearMap.adjoint_one, one_mul]

theorem sandwich_one (hu : u 0 = 1) (hv : v 0 = 1) (X : Op E) :
    sandwich u v 1 X = X * v 1 + ContinuousLinearMap.adjoint (u 1) * X := by
  rw [sandwich, convolve_one]
  change ContinuousLinearMap.adjoint (u 0) * (X * v 1) +
    ContinuousLinearMap.adjoint (u 1) * (X * v 0) = _
  rw [hu, hv, mul_one, ContinuousLinearMap.adjoint_one, one_mul]

def Jet (u : ℕ → Op E) (D : Op E) :=
  u 0 = 1 ∧ u 1 = (-Complex.I) • D

def reflected (u : ℕ → Op E) (n : ℕ) := ((-1 : ℂ)^n) • u n

omit [CompleteSpace E] in
theorem reflected_controlled (hu : Controlled u R) : Controlled (reflected u) R := by
  intro n
  rw [reflected, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact hu _

omit [CompleteSpace E] in
theorem value_reflected (u : ℕ → Op E) (x : ℝ) : value (reflected u) x = value u (-x) := by
  unfold value reflected
  refine tsum_congr fun n => ?_
  rw [smul_smul, ← mul_pow, mul_neg_one, Complex.ofReal_neg]

omit [CompleteSpace E] in
theorem Jet.reflected (hu : Jet u D) : Jet (reflected u) (-D) := by
  constructor
  · simp [Probe.reflected, hu.1]
  · simp [Probe.reflected, hu.2]

theorem Jet.linear (hu : Jet u D) (hD : ContinuousLinearMap.adjoint D = D) :
    ContinuousLinearMap.adjoint (u 1) = Complex.I • D := by
  rw [hu.2, map_smulₛₗ, map_neg, Complex.conj_I, neg_neg, hD]

#print axioms sandwich_zero
#print axioms sandwich_one
#print axioms Jet.linear

end QuantumLearning.Control.Probe
