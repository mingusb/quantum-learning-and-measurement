import GatePairGram

/-!
# The hybrid inequality

For a nonzero middle vector, subtract the component along its span
before applying Cauchy. Multiplying the residual by the squared norm
avoids division until the final inequality.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem self (x : E) : ⟪x,x⟫_ℂ = (↑(‖x‖^2) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

def residual (y x : E) := (↑(‖y‖^2) : ℂ) • x - ⟪y,x⟫_ℂ • y

theorem residual_inner (x y z : E) :
    ⟪residual y x,residual y z⟫_ℂ =
      ↑(‖y‖^2) * (↑(‖y‖^2) * ⟪x,z⟫_ℂ - ⟪x,y⟫_ℂ * ⟪y,z⟫_ℂ) := by
  simp only [residual,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,inner_conj_symm,self]
  ring

theorem residual_sq (x y : E) :
    ‖residual y x‖^2 = ‖y‖^2 * (‖x‖^2*‖y‖^2 - ‖⟪x,y⟫_ℂ‖^2) := by
  apply Complex.ofReal_injective
  rw [← self, residual_inner, self, ← inner_conj_symm y x, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, mul_comm (‖x‖^2)]
  push_cast
  rfl

theorem residual_norm (x y : E) :
    ‖residual y x‖ = ‖y‖ * Real.sqrt (‖x‖^2*‖y‖^2 - ‖⟪x,y⟫_ℂ‖^2) := by
  rw [← Real.sqrt_sq (norm_nonneg (residual y x)), residual_sq, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg y)]

theorem projection_bound (x y z : E) (hy : 0 < ‖y‖^2) :
    ‖⟪x,y⟫_ℂ‖ * ‖⟪y,z⟫_ℂ‖ - ‖y‖^2 * ‖⟪x,z⟫_ℂ‖ ≤
      Real.sqrt (‖x‖^2*‖y‖^2 - ‖⟪x,y⟫_ℂ‖^2) *
      Real.sqrt (‖z‖^2*‖y‖^2 - ‖⟪y,z⟫_ℂ‖^2) := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (residual y x) (residual y z)
  rw [residual_inner, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le,
    residual_norm, residual_norm, ← inner_conj_symm z y, RCLike.norm_conj] at h
  have ht := norm_sub_norm_le (⟪x,y⟫_ℂ * ⟪y,z⟫_ℂ) ((↑(‖y‖^2) : ℂ) * ⟪x,z⟫_ℂ)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le, norm_sub_rev] at ht
  apply (mul_le_mul_iff_right₀ hy).mp
  exact (mul_le_mul_of_nonneg_left ht hy.le).trans (h.trans_eq (by ring))

/-- Changing one slot reduces the absolute overlap by at most the
clipped one-call rule, also when the reaching probability is zero. -/
theorem hybrid (γ : Angle) (x y z : E) (hz : ‖z‖^2 = ‖y‖^2)
    (h : ‖y‖^2 * γ.k ≤ ‖⟪y,z⟫_ℂ‖) :
    (Gram.pair x y).cut γ ≤ ‖⟪x,z⟫_ℂ‖ := by
  rcases (sq_nonneg ‖y‖).eq_or_lt with hy|hy
  · have h0 : y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hy.symm)
    refine ((Gram.pair x y).cut_le γ).trans ?_
    simp only [Gram.pair,h0,inner_zero_right,norm_zero,norm_nonneg]
  have hp := projection_bound x y z hy
  have hs : Real.sqrt (‖z‖^2*‖y‖^2 - ‖⟪y,z⟫_ℂ‖^2) ≤ ‖y‖^2 * γ.s := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hy.le γ.hs,?_⟩
    rw [hz, mul_pow]
    have he := pow_le_pow_left₀ (mul_nonneg hy.le γ.hk) h 2
    rw [mul_pow] at he
    linarith only [he,congrArg (fun a => (‖y‖^2)^2 * a) γ.unit]
  have hu := hp.trans (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _))
  apply max_le (norm_nonneg _)
  apply (mul_le_mul_iff_right₀ hy).mp
  simp only [Gram.pair]
  linarith only [hu,mul_le_mul_of_nonneg_left h (norm_nonneg ⟪x,y⟫_ℂ)]

end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.residual_inner
#print axioms QuantumLearning.GatePair.projection_bound
#print axioms QuantumLearning.GatePair.hybrid
