import LearnBridgeOutcomes

/-!
# Completeness and Born weights for the recorded pulse
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x : ℝ} {m n k : ℕ}
variable {u v : ℕ → Op E} {D D' : Op E}

def IsometrySeries (u : ℕ → Op E) :=
  ∀ x : ℝ, |x| ≤ 1 → ContinuousLinearMap.adjoint (value u x) * value u x = 1

theorem result_total (hu : IsometrySeries u) (hx : |x| ≤ 1) :
    ∑ o : Out, effect (result u x o) 1 = (4:ℂ) • (1 : Op E) := by
  have hp : effect (value u x) 1 = 1 := by rw [effect, mul_one, hu x hx]
  have hm : effect (value u (-x)) 1 = 1 := by
    rw [effect, mul_one, hu (-x) (by rwa [abs_neg])]
  simp [Fintype.sum_prod_type, Fintype.sum_option, result, branch, y_total, hp, hm]
  module

def expect (e : E) : Op E →L[ℂ] ℂ := (innerSL ℂ e).comp (ContinuousLinearMap.apply ℂ E e)

omit [CompleteSpace E] in
theorem expect_apply (e : E) (D : Op E) : expect e D = inner ℂ e (D e) := rfl

omit [CompleteSpace E] in
theorem expect_one (e : E) : expect e 1 = (↑(‖e‖^2) : ℂ) := by
  change inner ℂ e e = _
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

theorem expect_effect (K X : Op E) (v : E) :
    expect v (effect K X) = expect (K v) X := by
  change inner ℂ v (ContinuousLinearMap.adjoint K (X (K v))) = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem branch_mass (hu : IsometrySeries u) (hx : |x| ≤ 1) (v : E) :
    ∑ o : Out, ‖result u x o v‖^2 = 4 * ‖v‖^2 := by
  have h := congrArg (expect v) (result_total hu hx)
  simp only [map_sum, expect_effect, expect_one, map_smul, smul_eq_mul] at h
  exact_mod_cast h

theorem expect_selected (s : Bool) (hu : Controlled u R) (hx : |x| ≤ 1) (X : Op E) (v : E) :
    expect v (value (selected s u) x X) =
    (4:ℂ)⁻¹ * ∑ o : Out, record s o * expect (result u x o v) X := by
  rw [value_selected s hu hx]
  simp only [map_sum, expect_effect, map_smul, smul_eq_mul]

#print axioms result_total
#print axioms branch_mass
#print axioms expect_selected

end QuantumLearning.Control.Probe
