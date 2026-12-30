import LearnBridgeDirectPinsker
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Likelihood ratio of two centered constant Gaussian fields
-/

open MeasureTheory Filter Finset ProbabilityTheory InformationTheory
open scoped Topology ENNReal ComplexConjugate NNReal Real
noncomputable section
namespace QuantumLearning.Stationary.Info
namespace Direct
open scoped Classical
open ProductTest Calibration
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type} {μ ν : Measure Ω}

variable {v w : ℝ≥0}

abbrev field (v : ℝ≥0) := gaussianReal 0 v

theorem field_ac (hv : v ≠ 0) (hw : w ≠ 0) : field v ≪ field w :=
  (gaussianReal_absolutelyContinuous _ hv).trans (gaussianReal_absolutelyContinuous' _ hw)

theorem log_density (hv : v ≠ 0) (x : ℝ) :
    Real.log (gaussianPDFReal 0 v x) =
      -(Real.log (2 * Real.pi) + Real.log v)/2 - x^2 / (2 * v) := by
  rw [gaussianPDFReal,sub_zero,Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_inv,Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  ring

def delta (v w : ℝ≥0) := (1/(2*(w:ℝ)) - 1/(2*(v:ℝ)))

def logTerm (v w : ℝ≥0) := Real.log ((v:ℝ)/w) / 2

theorem field_llr (hv : v ≠ 0) (hw : w ≠ 0) :
    llr (field v) (field w) =ᵐ[field v] fun x => delta v w * x^2 - logTerm v w := by
  apply (gaussianReal_absolutelyContinuous 0 hv).ae_le
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := volume) (field_ac hv hw),
    rnDeriv_gaussianReal 0 v,rnDeriv_gaussianReal 0 w] with x hx hxv hxw
  rw [Pi.mul_apply,field,field,hxv,hxw] at hx
  have hd := congrArg ENNReal.toReal hx
  rw [ENNReal.toReal_mul,toReal_gaussianPDF,toReal_gaussianPDF] at hd
  have hr := (eq_div_iff (gaussianPDFReal_pos _ _ _ hw).ne').mpr hd
  rw [llr_def]
  simp only [field,hr]
  rw [Real.log_div (gaussianPDFReal_pos _ _ _ hv).ne' (gaussianPDFReal_pos _ _ _ hw).ne',
    log_density hv,log_density hw,delta,logTerm,Real.log_div (by positivity) (by positivity)]
  ring

#print axioms field_llr

end Direct
end QuantumLearning.Stationary.Info
