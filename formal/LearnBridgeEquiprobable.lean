import LearnBridgePush
import Mathlib.MeasureTheory.Measure.Count

/-!
# Uniform probability on finite alphabets
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace QuantumLearning.ProductTest.Sharp

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

def uniform (I : Type*) [Fintype I] [MeasurableSpace I] : Measure I :=
  ((Fintype.card I : ℝ≥0∞)⁻¹) • Measure.count

instance [MeasurableSpace I] : IsProbabilityMeasure (uniform I) where
  measure_univ := by
    have h : (Fintype.card I : ℝ≥0∞) ≠ 0 := by positivity
    simp [uniform, ENat.card_eq_coe_fintype_card, h, ENNReal.inv_mul_cancel]

def flat (I : Type*) [Fintype I] [Nonempty I] : Law I where
  p _ := (Fintype.card I : ℝ)⁻¹
  pos _ := by positivity
  total := by
    have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
    simp [h]

theorem law_uniform [MeasurableSpace I] [MeasurableSingletonClass I] :
    lawOf (uniform I) = flat I := by
  unfold flat lawOf
  congr
  funext x
  simp [uniform, Measure.real]

theorem flat_avg (f : I → ℝ) :
    (flat I).avg f = (Fintype.card I : ℝ)⁻¹ * ∑ i, f i := by
  rw [Finset.mul_sum]
  rfl

theorem flat_prod (f : I × J → ℝ) :
    (flat (I × J)).avg f = (flat I).avg (fun i => (flat J).avg (fun j => f (i,j))) := by
  simp_rw [flat_avg]
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← Finset.mul_sum]
  rw [mul_inv, mul_assoc]

theorem flat_perm (e : Equiv.Perm I) (f : I → ℝ) :
    (flat I).avg (fun i => f (e i)) = (flat I).avg f := by
  rw [flat_avg, flat_avg, Equiv.sum_comp e f]

#print axioms law_uniform
#print axioms flat_prod

end QuantumLearning.ProductTest.Sharp
