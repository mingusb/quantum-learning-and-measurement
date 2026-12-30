import DustCounts
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Radial integration over an arbitrary bounded measurable region
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
open scoped Real

def around (s : Set ℂ) := Complex.polarCoord.symm ⁻¹' s
def radial (s : Set ℂ) : ℝ × ℝ → ℝ := (around s).indicator Prod.fst

theorem around_meas {s : Set ℂ} (hs : MeasurableSet s) : MeasurableSet (around s) := by
  have hc : Continuous (fun p => Complex.polarCoord.symm p) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  exact hs.preimage hc.measurable

theorem radial_int {s : Set ℂ} {r : ℝ} (hs : MeasurableSet s) (hr : s ⊆ impact r) :
    IntegrableOn (radial s) Complex.polarCoord.target volume := by
  rw [radial,integrableOn_indicator_iff (around_meas hs).nullMeasurableSet]
  have hh : IsCompact (Icc (0:ℝ) (2*r) ×ˢ Icc (-π) π) := isCompact_Icc.prod isCompact_Icc
  refine (ContinuousOn.integrableOn_compact hh continuous_fst.continuousOn).mono_set ?_
  intro p hp
  have ha := impact_member.mp (hr hp.1)
  change ‖Complex.polarCoord.symm p‖ ≤ 2*r at ha
  rw [Complex.norm_polarCoord_symm] at ha
  have hm := hp.2
  rw [Complex.polarCoord_target] at hm
  exact ⟨⟨le_of_lt hm.1,(le_abs_self _).trans ha⟩,Ioo_subset_Icc_self hm.2⟩

theorem radial_area {s : Set ℂ} {r : ℝ} (hs : MeasurableSet s) (hr : s ⊆ impact r) :
    volume.real s = ∫ θ in Ioo (-π) π, ∫ ρ in Ioi (0:ℝ), radial s (ρ,θ) := by
  have hf := radial_int hs hr
  have he : (∫ p in Complex.polarCoord.target, radial s p) = volume.real s := by
    rw [← integral_indicator_one hs,← Complex.integral_comp_polarCoord_symm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    change radial s p = p.1 • s.indicator (1 : ℂ → ℝ) (Complex.polarCoord.symm p)
    by_cases h : Complex.polarCoord.symm p ∈ s
    · rw [radial,indicator_of_mem (show p ∈ around s from h),indicator_of_mem h,
        Pi.one_apply,smul_eq_mul,mul_one]
    · rw [radial,indicator_of_notMem (show p ∉ around s from h),indicator_of_notMem h,smul_zero]
  rw [← he]
  rw [IntegrableOn,Complex.polarCoord_target,Measure.volume_eq_prod,← Measure.prod_restrict] at hf
  rw [Complex.polarCoord_target,Measure.volume_eq_prod,← Measure.prod_restrict]
  exact integral_prod_symm _ hf

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.around_meas
#print axioms QuantumLearning.Receiver.Grain.radial_int
#print axioms QuantumLearning.Receiver.Grain.radial_area

