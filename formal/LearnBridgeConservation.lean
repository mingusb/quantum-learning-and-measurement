import LearnBridgeFlux

/-!
# The Volterra propagator preserves the norm for every real pulse strength
-/

open MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Volterra

open Series Probe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : ℝ → Op E} {l r t a x : ℝ} {m n : ℕ}

theorem convolution_identity (h : Generator F a) (hs : Skew F) (l r : ℝ) :
    convolve (adj (terms F l r)) (terms F l r) = constant 1 := by
  funext n
  cases n with
  | zero =>
    rw [convolve_zero]
    change ContinuousLinearMap.adjoint (1 : Op E) * 1 = 1
    rw [ContinuousLinearMap.adjoint_one, one_mul]
  | succ n => exact flux_cancel h hs l r n

theorem norm_preserving (h : Generator F a) (hs : Skew F) (hlr : l ≤ r) :
    IsometrySeries (terms F l r) := by
  have hu := h.controlled ContinuousLinearMap.norm_id_le hlr
  intro x hx
  rw [← value_adj hu hx, ← value_convolve (adj_controlled hu) hu hx,
    convolution_identity h hs, value_constant]

#print axioms convolution_identity
#print axioms norm_preserving

end QuantumLearning.Control.Volterra
