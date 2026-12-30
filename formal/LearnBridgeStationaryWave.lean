import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Complex waves and the unit observation window
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}

def wave (w t : ℝ) := Complex.exp ((w:ℂ) * Complex.I * t)

def tone (n : ℤ) := wave (Real.pi * n)

def gain (w : ℝ) := ∫ t in Set.Ico (0:ℝ) 1, wave w t

def taper (w : ℝ) := ‖gain w‖^2

theorem wave_continuous (w : ℝ) : Continuous (wave w) := by unfold wave; fun_prop

theorem wave_int (w l r : ℝ) : IntegrableOn (wave w) (Set.Ico l r) :=
  (wave_continuous w).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

theorem wave_norm (w t : ℝ) : ‖wave w t‖ = 1 := by
  unfold wave
  rw [mul_right_comm,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]

theorem wave_zero (t : ℝ) : wave 0 t = 1 := by simp [wave]

theorem wave_conj (w t : ℝ) : conj (wave w t) = wave (-w) t := by
  simp [wave,← Complex.exp_conj]

theorem wave_add (x y t : ℝ) : wave (x+y) t = wave x t * wave y t := by
  simp [wave,add_mul,Complex.exp_add]

theorem wave_sub (x y t : ℝ) : wave (x-y) t = wave x t * conj (wave y t) := by
  rw [sub_eq_add_neg,wave_add,wave_conj]

theorem wave_lag (w t s : ℝ) : wave w (t-s) = wave w t * conj (wave w s) := by
  rw [wave_conj]
  simp only [wave,Complex.ofReal_add,mul_add,mul_neg,sub_eq_add_neg,Complex.exp_add,
    Complex.ofReal_neg,neg_mul]

theorem tone_norm (n : ℤ) (t : ℝ) : ‖tone n t‖ = 1 := wave_norm _ _

theorem tone_neg (n : ℤ) (t : ℝ) : tone (-n) t = conj (tone n t) := by
  rw [tone,tone,wave_conj,Int.cast_neg,mul_neg]

theorem fourier_tone (n : ℤ) (t : ℝ) :
    AddCircle.fourier n (t : AddCircle (2:ℝ)) = tone n t := by
  rw [AddCircle.fourier_coe_apply,tone,wave]
  congr 1
  push_cast
  ring

theorem gain_zero : gain 0 = 1 := by
  simp [gain,wave_zero,Measure.real,Real.volume_Ico]

theorem closed_gain (hx : x ≠ 0) :
    gain x = (Complex.exp (x * Complex.I) - 1) / (x * Complex.I) := by
  rw [gain,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  simp only [wave,integral_exp_mul_complex (mul_ne_zero (Complex.ofReal_ne_zero.mpr hx)
    Complex.I_ne_zero),Complex.ofReal_one,Complex.ofReal_zero,mul_zero,mul_one,Complex.exp_zero]

theorem gain_even (n : ℤ) (hn : n ≠ 0) : gain (2 * Real.pi * n) = 0 := by
  rw [closed_gain (by exact mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hn))]
  push_cast
  rw [show (2:ℂ) * ↑Real.pi * n * Complex.I = n * (2 * ↑Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I,sub_self,zero_div]

#print axioms fourier_tone
#print axioms closed_gain
#print axioms gain_even

end QuantumLearning.Stationary
