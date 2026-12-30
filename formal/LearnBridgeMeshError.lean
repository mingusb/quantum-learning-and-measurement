import LearnBridgeMeshRound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Uniform bound for the truncated and rounded covariance
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Bands
namespace Mesh
open Spectrum
open scoped Classical
variable {s M G t u v h w x R δ C : ℝ} {ℓ J p : ℕ} {n : ℤ} {A : Finset ℝ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M}

theorem lipschitz (x y : ℝ) (ht : |t| ≤ 1) :
    ‖wave (-x) t - wave (-y) t‖ ≤ |x-y| := by
  have he : wave (-x) t - wave (-y) t = wave (-y) t * (wave (y-x) t - 1) := by
    rw [mul_sub,← wave_add,mul_one,show -y+(y-x) = -x by ring]
  rw [he,norm_mul,wave_norm,one_mul,wave,show (↑(y-x):ℂ)*Complex.I*t =
    Complex.I * ↑((y-x)*t) by push_cast; ring]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_sub_comm]
  exact mul_le_of_le_one_right (abs_nonneg _) ht

theorem pointwise (P : Spectrum ι M) (hs : 0 < s) (hr : 0 < R) (hh : 0 < h)
    (i j : ι) (ht : |t| ≤ 1) :
    ∀ᵐ w ∂P.ν, ‖wave (-w) t * P.entry i j w - roundedKernel P R h i j t w‖ ≤
      (h + (R^s)⁻¹) * profile s w := by
  filter_upwards [P.entry_le i j] with w hw
  rw [roundedKernel,clipped]
  have hn := zero_le_one.trans (profile_one s w)
  split
  · rw [← sub_mul,norm_mul]
    exact ((mul_le_of_le_one_right (norm_nonneg _) hw).trans
      ((lipschitz _ _ ht).trans (bracket hh w).2)).trans
      ((le_mul_of_one_le_right hh.le (profile_one s w)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hn))
  next he =>
    rw [sub_zero,norm_mul,wave_norm,one_mul]
    have hr' : R^s ≤ profile s w := (Real.rpow_le_rpow hr.le
      (le_of_not_ge he) hs.le).trans (le_add_of_nonneg_left zero_le_one)
    exact hw.trans ((one_le_inv_mul₀ (by positivity : 0 < R^s)).mpr hr' |>.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hh.le) hn))

theorem bound (hp : Moment P s) (hs : 0 < s) (hr : 0 < R) (hh : 0 < h)
    (i j : ι) (ht : |t| ≤ 1) :
    ‖P.kernel i j t - (∫ w, roundedKernel P R h i j t w ∂P.ν)‖ ≤ (h + (R^s)⁻¹) * M := by
  have hf : Integrable (fun w => wave (-w) t * P.entry i j w) P.ν :=
    (P.entry_int i j).bdd_mul
      (show Continuous (fun w => wave (-w) t) by unfold wave; fun_prop).aestronglyMeasurable
        (Eventually.of_forall fun w => (wave_norm _ _).le)
  rw [kernel,← integral_sub hf (roundedKernel_int P R hh i j t)]
  refine (norm_integral_le_of_norm_le (hp.integrable.const_mul _)
    (pointwise P hs hr hh i j ht)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hp.bound (by positivity)

#print axioms lipschitz
#print axioms bound

end Mesh
end Bands
end QuantumLearning.Stationary
