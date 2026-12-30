import LearnBridgeSpectrum

/-!
# A continuous one-particle family realizing the ordered kernel on all time lags
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Spectrum

variable (P : Spectrum ι M)

abbrev Space := Lp (Fiber ι) 2 P.ν

def packet (i : ι) (t w : ℝ) := wave w t • P.vector i w

theorem packet_mem (i : ι) (t : ℝ) : MemLp (P.packet i t) 2 P.ν := by
  refine MemLp.of_bound (((show Continuous (fun w => wave w t) by unfold wave; fun_prop).stronglyMeasurable.smul (P.strong i)).aestronglyMeasurable) 1 ?_
  filter_upwards [P.vector_le i] with w hw
  rw [packet,norm_smul,wave_norm,one_mul]
  exact hw

def field (i : ι) (t : ℝ) : P.Space := (P.packet_mem i t).toLp _

theorem field_ae (i : ι) (t : ℝ) : ⇑(P.field i t) =ᵐ[P.ν] P.packet i t :=
  (P.packet_mem i t).coeFn_toLp

theorem field_pair (i j : ι) (t s : ℝ) :
    inner ℂ (P.field i t) (P.field j s) = P.kernel i j (t-s) := by
  rw [L2.inner_def,kernel]
  refine integral_congr_ae ?_
  filter_upwards [P.field_ae i t,P.field_ae j s] with w hi hj
  rw [hi,hj,packet,packet,entry,inner_smul_left,inner_smul_right,wave_lag,
    wave_conj,wave_conj,neg_neg,mul_assoc]

theorem field_norm_sq (i : ι) (t : ℝ) :
    ‖P.field i t‖^2 = (P.kernel i i 0).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),P.field_pair,sub_self]
  rfl

theorem field_bound (i : ι) (t : ℝ) : ‖P.field i t‖ ≤ Real.sqrt M := by
  apply (Real.le_sqrt (norm_nonneg _) P.nonneg).mpr
  rw [P.field_norm_sq]
  exact (Complex.re_le_norm _).trans (P.kernel_bound _ _ _)

theorem field_continuous (i : ι) : Continuous (P.field i) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun s => ‖P.field i s - P.field i t‖^2) := by
    simp_rw [norm_sub_sq (𝕜 := ℂ),P.field_norm_sq,P.field_pair,RCLike.re_to_complex]
    have hk := P.kernel_continuous i i
    fun_prop
  have h := hc.sqrt.tendsto t
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),Real.sqrt_zero] using h

theorem field_integrable (i : ι) : IntegrableOn (P.field i) time :=
  (P.field_continuous i).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

#print axioms field_pair
#print axioms field_bound
#print axioms field_continuous

end Spectrum
end QuantumLearning.Stationary
