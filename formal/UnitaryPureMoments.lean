import UnitaryPureSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Measurement moments and derivatives

The readout weights multiply the nominal amplitude coordinate by
coordinate. Their second moments and linear responses can therefore be
evaluated before any isometric change of output coordinates.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {Ω h : Type} [Fintype Ω] [Fintype h]

lemma pure_weighted_product {x y ψ : Ket Ω} {u v : Ω → ℝ}
    (hx : ∀ i, x i = (u i : ℂ) * ψ i) (hy : ∀ i, y i = (v i : ℂ) * ψ i) :
    ∑ i, ‖ψ i‖ ^ 2 * u i * v i = (⟪x,y⟫_ℂ).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.star_apply, hx, hy, Complex.star_def, Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma pure_weighted_mean {x ψ : Ket Ω} {u : Ω → ℝ}
    (hx : ∀ i, x i = (u i : ℂ) * ψ i) :
    ∑ i, ‖ψ i‖ ^ 2 * u i = (⟪x,ψ⟫_ℂ).re := by
  simpa using pure_weighted_product (v := fun _ => 1) (y := ψ) hx (fun i => by simp)

lemma pure_weighted_diff {ψ : ℝ → Ket Ω} {η z : Ket Ω} {u : Ω → ℝ}
    (hd : HasDerivAt ψ η 0) (hz : ∀ i, z i = (u i : ℂ) * ψ 0 i) :
    HasDerivAt (fun t : ℝ => ∑ i, ‖ψ t i‖ ^ 2 * u i) (2 * (⟪z,η⟫_ℂ).re) 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum, Finset.mul_sum]
  refine HasDerivAt.fun_sum (A := fun i t => ‖ψ t i‖ ^ 2 * u i) (fun i _ => ?_)
  have h : HasDerivAt (fun t => ψ t i) (η i) 0 :=
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  convert h.norm_sq.mul_const (u i) using 1
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply, RCLike.re_to_complex]
  simp only [Pi.star_apply, hz, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma pure_act_diff [DecidableEq h] {ψ : ℝ → Ket h} {η : Ket h}
    (R : Matrix Ω h ℂ) (hd : HasDerivAt ψ η 0) :
    HasDerivAt (fun t => act R (ψ t)) (act R η) 0 :=
  (R.toEuclideanLin.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd

#print axioms pure_weighted_product
#print axioms pure_weighted_diff
#print axioms pure_act_diff

end Phase.UnitaryMemory
