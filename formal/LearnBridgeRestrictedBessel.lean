import LearnBridgeFourierPeriod

/-!
# Vector tests restricted to an arbitrary part of the unit interval
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b c : ℝ} {I J : Set ℝ} {f g : ℝ → E}

open Bessel

structure Test (I : Set ℝ) (f : ℝ → E) (a : ℝ) : Prop where
  measurable : MeasurableSet I
  subset : I ⊆ time
  strong : StronglyMeasurable f
  limited : ∀ t ∈ I, ‖f t‖ ≤ a
  nonneg : 0 ≤ a

omit [InnerProductSpace ℂ E] in
theorem Test.finite (h : Test I f a) : volume I ≠ ∞ :=
  measure_ne_top_of_subset h.subset (by unfold time; simp [Real.volume_Ico])

omit [InnerProductSpace ℂ E] in
theorem Test.integrable (h : Test I f a) : IntegrableOn f I :=
  (integrableOn_const h.finite).mono' h.strong.aestronglyMeasurable
    ((ae_restrict_mem h.measurable).mono h.limited)

omit [InnerProductSpace ℂ E] in
theorem Test.integrable_sq (h : Test I f a) : IntegrableOn (fun t => ‖f t‖^2) I :=
  (show IntegrableOn (fun _ => a^2) I volume from integrableOn_const h.finite).mono'
    (((show Continuous (fun x : ℝ => x^2) by fun_prop).comp_stronglyMeasurable h.strong.norm).aestronglyMeasurable)
    ((ae_restrict_mem h.measurable).mono fun t ht => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (h.limited _ ht) 2)

omit [InnerProductSpace ℂ E] in
theorem Test.energy (h : Test I f a) : (∫ t in I, ‖f t‖^2) ≤ volume.real I * a^2 := by
  refine (integral_mono_ae h.integrable_sq (integrableOn_const h.finite)
    ((ae_restrict_mem h.measurable).mono fun t ht =>
      pow_le_pow_left₀ (norm_nonneg _) (h.limited t ht) 2)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul]

variable [CompleteSpace E]

theorem Test.bessel (h : Test I f a) {φ : ℤ → ℝ → ℂ} {u : Set ℝ}
    [IsFiniteMeasure (volume.restrict u)]
    (S : System (volume.restrict u) φ c) (hu : time ⊆ u) (s : Finset ℤ) :
    ∑ i ∈ s, ‖coeff (volume.restrict I) (φ i) f‖^2 ≤ c * (volume.real I * a^2) := by
  have hsub := Set.inter_eq_self_of_subset_right (h.subset.trans hu)
  have hi : Integrable (I.indicator f) (volume.restrict u) :=
    (integrable_indicator_iff h.measurable).mpr (by
      rw [IntegrableOn,Measure.restrict_restrict h.measurable,
        Set.inter_eq_self_of_subset_left (h.subset.trans hu)]
      exact h.integrable)
  have he (t : ℝ) : ‖I.indicator f t‖^2 = I.indicator (fun t => ‖f t‖^2) t := by
    by_cases ht : t ∈ I <;> simp [Set.indicator,ht]
  have hi₂ : Integrable (fun t => ‖I.indicator f t‖^2) (volume.restrict u) := by
    simp_rw [he]
    refine (integrable_indicator_iff h.measurable).mpr ?_
    rw [IntegrableOn,Measure.restrict_restrict h.measurable,
      Set.inter_eq_self_of_subset_left (h.subset.trans hu)]
    exact h.integrable_sq
  have hh := S.bessel s hi hi₂
  have he' (i : ℤ) : coeff (volume.restrict u) (φ i) (I.indicator f) =
      coeff (volume.restrict I) (φ i) f := by
    simp only [coeff,← Set.indicator_smul, setIntegral_indicator h.measurable,hsub]
  simp_rw [he',he] at hh
  rw [setIntegral_indicator h.measurable,hsub] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left h.energy S.positive.le)

#print axioms Test.energy
#print axioms Test.bessel

end QuantumLearning.Stationary
