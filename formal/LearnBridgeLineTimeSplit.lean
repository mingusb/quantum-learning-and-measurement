import LearnBridgeLineLayers

/-!
# Splitting two variable time integrals where the later coordinate changes
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

namespace Lines
namespace Expansion

open Wick
variable {ι Y : Type} [MeasurableSpace Y] {i : ι} {q t s a b B C : ℝ}
  {f g : List (Stamp ι) → ℂ} {c d : ℝ → ℝ} {k r : ℕ} {l : List (Stamp ι)}

open QuantumLearning.Control.Volterra
open Set

theorem slice_left (f : ℝ × ℝ → ℂ) (ht : t ∈ Ico 0 q) :
    (∫ s in Ico 0 q, firstLater.indicator f (t,s)) = ∫ s in Ico 0 t, f (t,s) := by
  calc
    _ = ∫ s in Ico 0 q, (Ico 0 t).indicator (fun s => f (t,s)) s := by
      refine setIntegral_congr_fun measurableSet_Ico fun s hs => ?_
      by_cases h : s < t <;> simp [firstLater,indicator,h,hs.1]
    _ = _ := by rw [setIntegral_indicator measurableSet_Ico,
      inter_eq_right.mpr (Ico_subset_Ico_right ht.2.le)]

theorem slice_right (f : ℝ × ℝ → ℂ) (ht : t ∈ Ico 0 q) :
    (∫ s in Ico 0 q, firstLaterᶜ.indicator f (s,t)) = ∫ s in Ico 0 t, f (s,t) := by
  calc
    _ = ∫ s in Ico 0 q, (Icc 0 t).indicator (fun s => f (s,t)) s := by
      refine setIntegral_congr_fun measurableSet_Ico fun s hs => ?_
      simp [firstLater,indicator,hs.1]
    _ = _ := by rw [setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr (Icc_subset_Ico_right ht.2),
      integral_Ico_eq_integral_Ioc,integral_Icc_eq_integral_Ioc]

theorem slice (f : ℝ → ℝ → ℂ) (hi : Integrable (Function.uncurry f)
    ((volume.restrict (Ico 0 q)).prod (volume.restrict (Ico 0 q)))) :
    (∫ u in Ico 0 q, ∫ t in Ico 0 q, f u t) =
      (∫ u in Ico 0 q, ∫ t in Ico 0 u, f u t) +
      (∫ t in Ico 0 q, ∫ u in Ico 0 t, f u t) := by
  refine Eq.trans (integral_prod _ hi).symm ?_
  rw [← integral_add_compl measured hi,← integral_indicator measured,
    ← integral_indicator measured.compl,integral_prod _ (hi.indicator measured),
    integral_prod_symm _ (hi.indicator measured.compl)]
  exact congrArg₂ (·+·)
    (setIntegral_congr_fun measurableSet_Ico fun _ ht => slice_left _ ht)
    (setIntegral_congr_fun measurableSet_Ico fun _ ht => slice_right _ ht)

#print axioms slice

end Expansion
end Lines
end QuantumLearning.Stationary
