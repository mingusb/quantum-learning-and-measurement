import LearnBridgeSpectralMode

/-!
# Identification of the tapered Fourier coefficients by Fubini
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Spectrum

variable (P : Spectrum ι M)

theorem weight_lags (w : ℝ) (n : ℤ) :
    (weight n w : ℂ) = ∫ t in lags, wave (-w) t * (triangular t • tone n t) := by
  have h := congrArg (starRingEnd ℂ) (taper_lag (w-Real.pi*n))
  rw [Complex.conj_ofReal,← integral_conj] at h
  refine h.symm.trans ?_
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  rw [Complex.real_smul,map_mul,Complex.conj_ofReal,wave_sub,map_mul,wave_conj,
    starRingEnd_self_apply,Complex.real_smul,tone]
  ring

theorem mode_fubini (i j : ι) (n : ℤ) :
    Integrable (Function.uncurry (fun w t =>
      wave (-w) t * (triangular t • tone n t) * P.entry i j w))
      (P.ν.prod (volume.restrict lags)) := by
  have hi : IntegrableOn (fun t => triangular t • tone n t) lags :=
    (show Continuous (fun t => triangular t • tone n t) by
      unfold triangular tone wave
      fun_prop).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hp := Integrable.op_fst_snd (op := fun x y : ℂ => y*x)
    (by unfold Function.uncurry; fun_prop)
    ⟨1,fun x y => by rw [one_mul,norm_mul,mul_comm]⟩ (P.entry_int i j) hi
  simp only [mul_assoc]
  exact hp.bdd_mul
    (show Continuous (fun z : ℝ × ℝ => wave (-z.1) z.2) by unfold wave; fun_prop).aestronglyMeasurable
    (Eventually.of_forall fun _ => (wave_norm _ _).le)

theorem mode_fourier (i j : ι) (n : ℤ) :
    P.mode i j n = ∫ t in lags, tone n t * damped (P.kernel i j) t := by
  simp only [mode,weight_lags,← integral_mul_const]
  rw [integral_integral_swap (P.mode_fubini i j n)]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  rw [damped,kernel,← integral_smul,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [Complex.real_smul]
  ring

#print axioms weight_lags
#print axioms mode_fourier

end Spectrum
end QuantumLearning.Stationary
