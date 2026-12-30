import LearnBridgeSmallSignal

/-!
# Sine and cosine probes recover the original complex Fourier vectors
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

abbrev Channel (ι : Type) := ι × Bool

def realTone (n : ℤ) (b : Bool) (t : ℝ) := if b then (tone n t).im else (tone n t).re

theorem realTone_sin (n : ℤ) (t : ℝ) :
    realTone n true t = Real.sin (Real.pi * n * t) := by
  simp only [realTone,↓reduceIte,tone,wave,mul_right_comm _ Complex.I,
    ← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_im]

theorem realTone_cos (n : ℤ) (t : ℝ) :
    realTone n false t = Real.cos (Real.pi * n * t) := by
  simp only [realTone,Bool.false_eq_true,↓reduceIte,tone,wave,mul_right_comm _ Complex.I,
    ← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_re]

theorem realTone_continuous (n : ℤ) (b : Bool) : Continuous (realTone n b) := by
  cases b
  · exact (wave_continuous _).re
  exact (wave_continuous _).im

theorem realTone_bound (n : ℤ) (b : Bool) (t : ℝ) : |realTone n b t| ≤ 1 := by
  cases b
  · exact (Complex.abs_re_le_norm _).trans_eq (tone_norm _ _)
  exact (Complex.abs_im_le_norm _).trans_eq (tone_norm _ _)

theorem fullTone (n : ℤ) (t : ℝ) :
    tone n t = (realTone n false t : ℂ) + Complex.I * realTone n true t := by
  rw [mul_comm]
  exact (Complex.re_add_im _).symm

theorem fullTone_neg (n : ℤ) (t : ℝ) :
    tone (-n) t = (realTone n false t : ℂ) - Complex.I * realTone n true t := by
  rw [tone_neg,fullTone,map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I,
    neg_mul,sub_eq_add_neg]

namespace Spectrum

variable (P : Spectrum ι M) (n : ℤ) (a : Channel ι)

def component := ∫ t in time, (realTone n a.2 t : ℂ) • P.field a.1 t

theorem component_int : IntegrableOn (fun t => (realTone n a.2 t : ℂ) • P.field a.1 t) time :=
  (show Continuous (fun t => (realTone n a.2 t : ℂ) • P.field a.1 t) by
    have h := realTone_continuous n a.2
    have he := P.field_continuous a.1
    fun_prop).continuousOn.integrableOn_Icc.mono_set
    Set.Ico_subset_Icc_self

theorem component_bound : ‖P.component n a‖ ≤ Real.sqrt M := by
  refine (norm_setIntegral_le_of_norm_le_const (by simp [time,Real.volume_Ico])
    (C := Real.sqrt M) (fun t _ => ?_)).trans_eq ?_
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (realTone_bound _ _ _)).trans (P.field_bound _ _)
  simp [Measure.real,time,Real.volume_Ico]

theorem coefficient_parts (i : ι) :
    P.coefficient i n = P.component n (i,false) - Complex.I • P.component n (i,true) := by
  simp only [coefficient,fullTone_neg,sub_smul,mul_smul]
  refine Eq.trans (integral_sub (P.component_int n (i,false)) ((P.component_int n (i,true)).smul Complex.I)) ?_
  simp only [integral_smul,component]

theorem coefficient_neg_parts (i : ι) :
    P.coefficient i (-n) = P.component n (i,false) + Complex.I • P.component n (i,true) := by
  simp only [coefficient,neg_neg,fullTone n,add_smul,mul_smul]
  refine Eq.trans (integral_add (P.component_int n (i,false)) ((P.component_int n (i,true)).smul Complex.I)) ?_
  simp only [integral_smul,component]

#print axioms component_bound
#print axioms coefficient_parts
#print axioms coefficient_neg_parts

end Spectrum
end QuantumLearning.Stationary
