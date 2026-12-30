import LearnBridgeInteraction

/-!
# Integration over the last interaction time
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

namespace LastTime
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Times (n+1) → V}

theorem join_domain {x : Times n} {t : ℝ} (ht : t ∈ Set.Icc 0 T) (hx : ∀ i, x i ≠ t) :
    join n (t,x) ∈ simplex T (n+1) ↔ x ∈ simplex t n := by
  rw [join_apply,simplex_snoc]
  constructor
  · rintro ⟨h,_,hl⟩
    exact ⟨fun i _ => ⟨(h.1 i (Set.mem_univ _)).1,(hl i).le⟩,h.2⟩
  intro h
  refine ⟨⟨fun i _ => ⟨(h.1 i (Set.mem_univ _)).1,?_⟩,h.2⟩,ht,?_⟩
  · exact (h.1 i (Set.mem_univ _)).2.trans ht.2
  intro i
  exact lt_of_le_of_ne (h.1 i (Set.mem_univ _)).2 (hx i)

def slice (f : Times (n+1) → V) (t : ℝ) := ∫ x in simplex t n, f (snoc x t)

theorem fiber (f : Times (n+1) → V) (T : ℝ) :
    (fun t => ∫ x : Times n, (simplex T (n+1)).indicator f (join n (t,x))) =
      (Set.Icc 0 T).indicator (slice f) := by
  funext t
  by_cases ht : t ∈ Set.Icc 0 T
  · rw [Set.indicator_of_mem ht,slice,← integral_indicator (simplex_measurable _ _)]
    apply integral_congr_ae
    filter_upwards [off_endpoint t n] with x hx
    by_cases hs : x ∈ simplex t n
    · rw [Set.indicator_of_mem ((join_domain ht hx).mpr hs),Set.indicator_of_mem hs,join_apply]
    rw [Set.indicator_of_notMem (mt (join_domain ht hx).mp hs),Set.indicator_of_notMem hs]
  rw [Set.indicator_of_notMem ht]
  refine Eq.trans ?_ (show (∫ _x : Times n, (0:V)) = 0 by simp)
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro x
  simp only [join_apply]
  exact Set.indicator_of_notMem (fun h => ht (simplex_snoc.mp h).2.1) _

theorem simplex_fubini (hi : IntegrableOn f (simplex T (n+1))) :
    (∫ x in simplex T (n+1), f x) = ∫ t in Set.Ico 0 T, slice f t := by
  have hh := (join_preserving n).integrable_comp_of_integrable
    ((integrable_indicator_iff (simplex_measurable T (n+1))).mpr hi)
  rw [← integral_indicator (simplex_measurable T (n+1)),
    ← (join_preserving n).integral_comp']
  refine (integral_prod _ hh).trans ?_
  simp only [Function.comp_apply]
  rw [fiber,integral_indicator measurableSet_Icc,setIntegral_congr_set Ico_ae_eq_Icc]

theorem slice_integrable (hi : IntegrableOn f (simplex T (n+1))) :
    IntegrableOn (slice f) (Set.Ico 0 T) := by
  have hh := (join_preserving n).integrable_comp_of_integrable
    ((integrable_indicator_iff (simplex_measurable T (n+1))).mpr hi)
  have h := Integrable.integral_prod_left hh
  simp only [Function.comp_apply] at h
  rw [fiber,integrable_indicator_iff measurableSet_Icc] at h
  exact h.mono_set Set.Ico_subset_Icc_self

#print axioms simplex_fubini
#print axioms slice_integrable

end LastTime
end QuantumLearning.Control
