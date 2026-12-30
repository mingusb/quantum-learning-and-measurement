import LearnBridgeRevealBranch
import LearnBridgeRecordMeasure
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Relative entropy on finite records with singular outcomes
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

variable [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] (P Q : Law X)

theorem point (x : X) : record P {x} = ENNReal.ofReal (P.p x) := by
  rw [record_apply P (measurableSet_singleton x)]
  simp [Law.avg, Set.indicator]

theorem atom (x : X) : (record P).real {x} = P.p x := by
  rw [measureReal_def,point, ENNReal.toReal_ofReal (P.pos x)]

theorem zero (x : X) : record P {x} = 0 ↔ P.p x = 0 := by
  rw [point, ENNReal.ofReal_eq_zero]
  exact ⟨fun h => h.antisymm (P.pos x),fun h => h.le⟩

theorem ac : record P ≪ record Q ↔ ∀ x, Q.p x = 0 → P.p x = 0 := by
  refine ⟨fun h x hx => (zero P x).mp (h ((zero Q x).mpr hx)),fun h => ?_⟩
  apply Measure.AbsolutelyContinuous.mk
  intro S hS hz
  rw [record_apply P hS,Law.avg]
  suffices ∑ x, P.p x * S.indicator (1 : X → ℝ) x = 0 by rw [this,ENNReal.ofReal_zero]
  refine sum_eq_zero fun x _ => ?_
  by_cases hx : x ∈ S
  · have hq := measure_mono_null (Set.singleton_subset_iff.mpr hx) hz
    rw [h x ((zero Q x).mp hq),zero_mul]
  · simp [hx]

theorem finite_kl (h : record P ≪ record Q) :
    klDiv (record P) (record Q) = ENNReal.ofReal (divergence P Q) := by
  rw [klDiv_of_ac_of_integrable h .of_finite,probReal_univ,probReal_univ,
    add_sub_cancel_right,integral_fintype .of_finite,divergence,Law.avg]
  refine congrArg ENNReal.ofReal (sum_congr rfl fun x _ => ?_)
  rw [atom,smul_eq_mul]
  by_cases hx : Q.p x = 0
  · simp [(ac P Q).mp h x hx]
  have hd := Measure.setIntegral_toReal_rnDeriv h {x}
  rw [integral_singleton,atom,atom,smul_eq_mul] at hd
  have he := (eq_div_iff hx).mpr ((mul_comm _ _).trans hd)
  rw [llr_def,ratio]
  simp only [he]

#print axioms ac
#print axioms finite_kl

end Direct
end QuantumLearning.Stationary.Info
