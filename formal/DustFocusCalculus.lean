import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp

/-!
# Real matrix calculus in the transverse impact plane
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Focus

open Set MeasureTheory Matrix
open scoped Matrix.Norms.Operator
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
def trMap : Mat →L[ℝ] ℝ := (traceLinearMap (Fin 2) ℝ ℝ).toContinuousLinearMap
def trpMap : Mat →L[ℝ] Mat :=
  (transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toLinearMap.toContinuousLinearMap
def component (i j : Fin 2) : Mat →L[ℝ] ℝ := (entryLinearMap ℝ ℝ i j).toContinuousLinearMap

variable {t : ℝ} {J : ℝ → Mat} {B : Mat}

theorem tr_rate (h : HasDerivAt J B t) :
    HasDerivAt (fun u => trace (J u)) (trace B) t :=
  trMap.hasFDerivAt.comp_hasDerivAt t h

theorem trp_rate (h : HasDerivAt J B t) :
    HasDerivAt (fun u => (J u)ᵀ) Bᵀ t :=
  trpMap.hasFDerivAt.comp_hasDerivAt t h

theorem entry_rate (h : HasDerivAt J B t) (i j : Fin 2) :
    HasDerivAt (fun u => J u i j) (B i j) t :=
  (component i j).hasFDerivAt.comp_hasDerivAt t h

theorem inverse_rate (h : HasDerivAt J B t) (d : 0 < (J t).det) :
    HasDerivAt (fun u => (J u)⁻¹) (-((J t)⁻¹ * B * (J t)⁻¹)) t := by
  have hm := (Matrix.isUnit_iff_isUnit_det (J t)).mpr (isUnit_iff_ne_zero.mpr d.ne')
  have hf := hasFDerivAt_ringInverse (𝕜 := ℝ) hm.unit
  have hr := hf.comp_hasDerivAt t h
  have he : (↑hm.unit⁻¹ : Mat) = (J t)⁻¹ := by
    rw [nonsing_inv_eq_ringInverse]
    exact (Ring.inverse_unit hm.unit).symm
  change HasDerivAt (Ring.inverse ∘ J)
    (-((↑hm.unit⁻¹ : Mat) * B * (↑hm.unit⁻¹ : Mat))) t at hr
  simpa only [Function.comp_def,he,nonsing_inv_eq_ringInverse] using! hr

end QuantumLearning.Receiver.Grain.Focus

#print axioms QuantumLearning.Receiver.Grain.Focus.tr_rate
#print axioms QuantumLearning.Receiver.Grain.Focus.trp_rate
#print axioms QuantumLearning.Receiver.Grain.Focus.entry_rate
#print axioms QuantumLearning.Receiver.Grain.Focus.inverse_rate

