import StopBridgePoissonMass
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset InnerProductSpace
namespace Average
open Local

def supporting (a v : ℂ) := (2 * conj a * v - (‖a‖^2:ℂ)).re

def slopeEnergy (a : ℂ) (f : ℂ → ℂ) (z : ℂ) :=
  ENNReal.ofReal (‖f z - a‖^2 / ‖z-1‖^2)

theorem support_self (a : ℂ) : supporting a a = ‖a‖^2 := by
  rw [supporting,mul_assoc,Complex.conj_mul',← Complex.ofReal_pow,two_mul,add_sub_cancel_right,Complex.ofReal_re]

theorem support_lower (a v : ℂ) : supporting a v ≤ ‖v‖^2 := by
  have h := sq_nonneg ‖v-a‖
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,mul_comm v] at h
  rw [supporting,mul_assoc,← Complex.ofReal_pow,Complex.sub_re,Complex.ofReal_re,
    two_mul,Complex.add_re]
  linarith

theorem support_harmonic (hf : inside f) (a : ℂ) :
    HarmonicOnNhd (fun z => supporting a (f z)) (closedBall 0 1) := by
  intro z hz
  have hh : AnalyticAt ℂ (fun v => 2 * conj a * f v - (‖a‖^2:ℂ)) z :=
    (analyticAt_const.mul (hf z hz)).sub analyticAt_const
  exact hh.harmonicAt_re

theorem circle_majorant (hf : inside f) (hw : w ∈ ball (0:ℂ) 1) :
    ENNReal.ofReal (‖f w‖^2) ≤ mean w (fun z => ENNReal.ofReal (‖f z‖^2)) := by
  have hc := AnalyticOnNhd.continuousOn hf
  have hh := support_harmonic hf (f w)
  have he : ContinuousOn (fun z => ‖f z‖^2) (closedBall 0 1) := hc.norm.pow 2
  rw [mean_integral hw he (fun _ => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← support_self (f w),← support_identity hw hh]
  refine integral_mono (kernel_integrable hw hh.continuousOn) (kernel_integrable hw he) ?_
  exact fun t => mul_le_mul_of_nonneg_left (support_lower _ _) (kernel_positive hw _)

theorem off_anchor {u : ℂ} (he : f 1 = u) (hz : z ≠ 1) :
    slopeEnergy u f z = ENNReal.ofReal (‖dslope f 1 z‖^2) := by
  rw [slopeEnergy,dslope_of_ne _ hz,slope_def_field,norm_div,div_pow,he]

theorem slope_mean {u : ℂ} (hf : inside f) (he : f 1 = u) (hw : w ∈ ball (0:ℂ) 1) :
    slopeEnergy u f w ≤ mean w (slopeEnergy u f) := by
  have hn : w ≠ 1 := fun hh => by simp [hh] at hw
  rw [off_anchor he hn]
  refine (circle_majorant (AnalyticOnNhd.dslope hf 1) hw).trans_eq ?_
  apply lintegral_congr_ae
  have h : ∀ᵐ t ∂angles, circle t - 1 ≠ 0 := boundary_nonzero
    (f:=fun z => z-1) (fun _ _ => analyticAt_id.sub analyticAt_const)
    (w:=0) (by simp) (by simp)
  filter_upwards [h] with t ht
  rw [off_anchor he (sub_ne_zero.mp ht)]

#print axioms circle_majorant
#print axioms slope_mean
end Average
end Phase.Certification.Integrated
