import LearnBridgeTimeTriangle

/-!
# Adjoint integration and skew-adjoint generators
-/

open MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Volterra

open Series Probe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : ℝ → Op E} {l r t a x : ℝ} {m n : ℕ}

def Skew (F : ℝ → Op E) := ∀ t, star (F t) = -F t

def dagger : Op E →L⋆[ℂ] Op E :=
  (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := E) (F := E)).toContinuousLinearEquiv.toContinuousLinearMap

theorem star_integral {μ : Measure ℝ} (hf : Integrable F μ) :
    star (∫ t, F t ∂μ) = ∫ t, star (F t) ∂μ := by
  have hc : ∀ (r : ℝ) (z : ℂ), conj (r • z) = r • conj z := by
    intro r z
    simp [Complex.real_smul]
  exact (ContinuousLinearMap.integral_comp_commSL hc dagger hf).symm

theorem star_iter (h : Generator F a) (l r : ℝ) (n : ℕ) :
    star (iter F l (n+1) r) = ∫ s in Ico l r, star (F s * iter F l n s) := by
  rw [iter, star_integral (h.integrable l r n)]

def flux (F : ℝ → Op E) (l r : ℝ) (m n : ℕ) :=
  ∫ s in Ico l r, star (iter F l m s) * F s * iter F l n s

theorem flux_zero (F : ℝ → Op E) (l r : ℝ) (n : ℕ) :
    iter F l (n+1) r = flux F l r 0 n := by
  simp only [flux, iter, star_one, one_mul]

theorem flux_last (h : Generator F a) (hs : Skew F) (l r : ℝ) (m : ℕ) :
    star (iter F l (m+1) r) = -flux F l r m 0 := by
  rw [star_iter h]
  simp only [flux, star_mul, hs _, mul_neg, iter, mul_one, integral_neg]

#print axioms star_integral
#print axioms flux_last

end QuantumLearning.Control.Volterra
