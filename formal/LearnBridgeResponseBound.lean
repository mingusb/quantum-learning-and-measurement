import LearnBridgeResponseLayers

/-!
# Uniform operational comparison for controlled scalar Dyson responses
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n : ℕ} {T a δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {M : Bath E a} {N : Bath F a} {K : Letters q} {J : Letters p}
variable {m : ℕ}

namespace Weight

variable (W : Weight)

theorem summable (ha : 0 < a) (hT : 0 ≤ T) (M : Bath E a) :
    Summable (W.layer T M) :=
  (majorant_sum 1 (6*a*T)).summable.of_norm_bounded (W.layer_bound ha hT M)

theorem layer_tail_bound (ha : 0 < a) (hT : 0 ≤ T) (M : Bath E a) (N : Bath F a) (n : ℕ) :
    ‖W.layer T M n - W.layer T N n‖ ≤ majorant 2 (6*a*T) n := by
  refine (norm_sub_le _ _).trans ((add_le_add (W.layer_bound ha hT M n)
    (W.layer_bound ha hT N n)).trans_eq ?_)
  unfold majorant
  ring

theorem truncation (ha : 0 < a) (hT : 0 ≤ T) (M : Bath E a) (N : Bath F a) :
    Truncation T M N ‖W.response T M - W.response T N‖ := by
  intro m
  let d := fun n => W.layer T M n - W.layer T N n
  have hs : Summable d := (W.summable ha hT M).sub (W.summable ha hT N)
  have he : W.response T M - W.response T N = ∑' n, d n :=
    ((W.summable ha hT M).tsum_sub (W.summable ha hT N)).symm
  rw [he, ← hs.sum_add_tsum_nat_add (m+1)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have h₀ : d 0 = 0 := sub_eq_zero.mpr (W.layer_zero _ _ _)
    rw [sum_range_succ', h₀, add_zero]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => W.layer_difference ha M N T _)
  · have ht := ((summable_nat_add_iff (m+1)).mpr hs).norm
    exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum
      (fun i => W.layer_tail_bound ha hT M N _)
      ((summable_nat_add_iff (m+1)).mpr (majorant_sum 2 (6*a*T)).summable))

end Weight

def Dominated (T : ℝ) (M : Bath E a) (N : Bath F a) (d : ℝ) :=
  ∀ r : ℝ, 0 ≤ r → r < d → ∃ W : Weight, r < ‖W.response T M - W.response T N‖

theorem Dominated.truncation {d : ℝ} (hd : Dominated T M N d) (ha : 0 < a) (hT : 0 ≤ T) :
    Truncation T M N d := by
  intro m
  by_contra! h
  obtain ⟨W,hw⟩ := hd _ (add_nonneg (partialGap_nonneg T M N m)
    (tailError_nonneg ha.le hT m)) h
  exact hw.not_ge (W.truncation ha hT M N m)

#print axioms Weight.truncation
#print axioms Dominated.truncation

end QuantumLearning.Control
