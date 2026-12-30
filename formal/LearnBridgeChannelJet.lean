import LearnBridgeLocalTail
import LearnBridgeCellPulse

/-!
# First-order expansion in the norm on Heisenberg maps
-/

open MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Volterra

open Series Probe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : ℝ → Op E} {l b r t a x : ℝ} {m n : ℕ}

def derivation (D : Op E) := right D - left D

omit [CompleteSpace E] in
theorem derivation_op (D X : Op E) : derivation D X = X*D - D*X := rfl

omit [CompleteSpace E] in
theorem derivation_norm (D : Op E) : ‖derivation D‖ ≤ 2 * ‖D‖ := by
  rw [two_mul]
  exact (norm_sub_le (right D) (left D)).trans (add_le_add (right_bound D) (left_bound D))

omit [CompleteSpace E] in
theorem terms_first (F : ℝ → Op E) (l r : ℝ) :
    terms F l r 1 = ∫ t in Ico l r, F t := by simp [terms, iter]

theorem sandwich_start (F : ℝ → Op E) (l r : ℝ) :
    sandwich (terms F l r) (terms F l r) 0 = 1 :=
  ContinuousLinearMap.ext fun X => sandwich_zero rfl rfl X

theorem sandwich_linear (h : Generator F a) (hs : Skew F) (l r : ℝ) :
    sandwich (terms F l r) (terms F l r) 1 =
      derivation (∫ t in Ico l r, F t) := by
  apply ContinuousLinearMap.ext
  intro X
  rw [sandwich_one (u := terms F l r) (v := terms F l r) rfl rfl, terms_first,
    ← ContinuousLinearMap.star_eq_adjoint,
    star_integral (Probe.Generator.local_integrable h l r), derivation_op]
  simp only [hs _, integral_neg, neg_mul, sub_eq_add_neg]

theorem channel_jet (h : Generator F a) (hs : Skew F) (hlr : l ≤ r) :
    ‖channel F l r - (1 + derivation (∫ t in Ico l r, F t))‖ ≤ tail (2*a*(r-l)) 2 := by
  have hu := h.controlled ContinuousLinearMap.norm_id_le hlr
  have hr := (sandwich_controlled hu hu).first_order
  rw [← channel_series h hlr, sandwich_start, sandwich_linear h hs, ← two_mul, ← mul_assoc] at hr
  exact hr

#print axioms channel_jet

end QuantumLearning.Control.Volterra
