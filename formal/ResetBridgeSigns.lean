import ResetBridgeFresh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import PhaseParityEstimate

/-!
# A unit-disk statistic for biased signs

The product has a computable radius and a sum of arguments.  Rotating
by the middle argument gives a lower bound on the distance of the means.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

namespace Records

variable {ι Ω : Type} [Fintype ι] [Fintype Ω]

def factor (w x : ℝ) : ℂ := ⟨1 / Real.sqrt (1+w^2),w*x / Real.sqrt (1+w^2)⟩

def modulus (w x : ℝ) : ℝ := Real.sqrt (1+(w*x)^2) / Real.sqrt (1+w^2)

def rotation (u : ℝ) : ℂ := Complex.exp (u * Complex.I)

lemma factor_disk (w : ℝ) {x : ℝ} (hx : |x| ≤ 1) : ‖factor w x‖ ≤ 1 := by
  have hx' : x^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  apply le_of_sq_le_sq _ zero_le_one
  rw [Complex.sq_norm,Complex.normSq_apply,factor]
  dsimp only
  rw [← sq,← sq,div_pow,div_pow,← add_div,Real.sq_sqrt (by positivity),one_pow,
    div_le_iff₀ (by positivity),mul_pow]
  linarith only [mul_le_mul_of_nonneg_left hx' (sq_nonneg w)]

lemma factor_avg {p : Ω → ℝ} (hp : Law p) (f : Ω → ℝ) (w : ℝ) :
    expect p (fun y => factor w (f y)) = factor w (avg p f) := by
  apply Complex.ext
  · simp only [expect,factor,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,← Finset.sum_mul,hp.2,one_mul]
  · simp only [expect,factor,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,zero_div,add_zero,← mul_div_assoc,← Finset.sum_div,avg,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

lemma polar_factor (w x : ℝ) :
    factor w x = (modulus w x : ℂ) * rotation (Real.arctan (w*x)) := by
  have h : 0 < Real.sqrt (1+(w*x)^2) := by positivity
  apply Complex.ext
  · rw [factor,rotation,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,Complex.exp_ofReal_mul_I_re,Real.cos_arctan,modulus]
    dsimp only
    field_simp
  · rw [factor,rotation,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      add_zero,Complex.exp_ofReal_mul_I_im,Real.sin_arctan,modulus]
    dsimp only
    field_simp

theorem product_formula (w x : ι → ℝ) :
    (∏ i, factor (w i) (x i)) = ((∏ i, modulus (w i) (x i) : ℝ) : ℂ) *
      rotation (∑ i, Real.arctan (w i*x i)) := by
  simp only [polar_factor,rotation,Finset.prod_mul_distrib,Complex.ofReal_prod,
    Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]

lemma radial_lower (w x : ℝ) : Real.exp (-(w^2/2)) ≤ modulus w x := by
  rw [Real.exp_neg,Real.exp_half,modulus]
  have hu : 1 ≤ Real.sqrt (1+(w*x)^2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (w*x)])
  rw [← one_div]
  refine (div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < Real.sqrt (1+w^2)) ?_).trans
    (div_le_div_of_nonneg_right hu (by positivity))
  exact Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp (w^2)])

theorem product_radius {w : ι → ℝ} (hw : ∑ i, (w i)^2 = 1) (x : ι → ℝ) :
    3/5 ≤ ∏ i, modulus (w i) (x i) := by
  refine (exp_neg_half_lower (le_refl (1/2))).trans ?_
  rw [show -(1/2 : ℝ) = ∑ i, -((w i)^2/2) by rw [Finset.sum_neg_distrib,
    ← Finset.sum_div,hw],Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    (fun i _ => radial_lower (w i) (x i))

lemma rotation_mul (x y : ℝ) : rotation x * rotation y = rotation (x+y) := by
  rw [rotation,rotation,rotation,← Complex.exp_add,Complex.ofReal_add,add_mul]

theorem polar_separation {r s x y : ℝ} (hr : 3/5 ≤ r) (hs : 3/5 ≤ s)
    (h : 0 ≤ Real.sin ((y-x)/2)) :
    3/5 * Real.sin ((y-x)/2) ≤
      ‖(s:ℂ) * rotation y - (r:ℂ) * rotation x‖/2 := by
  let u := -(x+y)/2
  have hu : ‖rotation u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h₁ := Complex.im_le_norm
    (((s:ℂ) * rotation y - (r:ℂ) * rotation x) * rotation u)
  rw [norm_mul,hu,mul_one,sub_mul,mul_assoc,mul_assoc (r:ℂ),rotation_mul,rotation_mul,
    show y+u = (y-x)/2 by unfold u;ring,show x+u = -((y-x)/2) by unfold u;ring] at h₁
  simp only [rotation,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,Complex.exp_ofReal_mul_I_im,Real.sin_neg] at h₁
  unfold rotation
  linarith only [h₁,mul_le_mul_of_nonneg_right hr h,mul_le_mul_of_nonneg_right hs h]

end Records
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Records.product_formula
#print axioms QuantumLearning.Reset.Records.product_radius
#print axioms QuantumLearning.Reset.Records.polar_separation
