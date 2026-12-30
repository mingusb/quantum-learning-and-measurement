import OrderAbs

/-!
# Strictly positive scaling including disconnected and singular blocks
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

variable {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ}

theorem one_positive (p : H.PosSemidef) (z : ∀ i j, i ≠ j → H i j ≤ 0) (j : n) :
    ∃ v : n → ℝ, 0 ≤ v ∧ 0 < v j ∧ 0 ≤ H *ᵥ v := by
  rcases point_source_or_kernel p.isHermitian j with ⟨u,h,k⟩|⟨u,h⟩
  · have t : 0 ≤ H *ᵥ u := h.ge
    exact ⟨|u|, abs_nonneg _, abs_pos.mpr k,(abs_source p z t).symm ▸ t⟩
  · have t : 0 ≤ H *ᵥ u := by
      rw [h]
      intro i
      simp [Pi.single_apply]
      split <;> norm_num
    refine ⟨|u|,abs_nonneg _,?_,(abs_source p z t).symm ▸ t⟩
    by_contra! hz
    have uj : |u| j = 0 := le_antisymm hz (abs_nonneg u j)
    have d : (H *ᵥ |u|) j ≤ 0 := by
      refine Finset.sum_nonpos ?_
      intro i _
      by_cases ji : j = i
      · subst i
        rw [uj, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (z j i ji) (abs_nonneg u i)
    norm_num [abs_source p z t,h] at d

theorem positive_scale (p : H.PosSemidef) (z : ∀ i j, i ≠ j → H i j ≤ 0) :
    ∃ v : n → ℝ, (∀ j, 0 < v j) ∧ 0 ≤ H *ᵥ v := by
  choose u hu a b using one_positive p z
  refine ⟨∑ i, u i, ?_, ?_⟩
  · intro j
    simp only [Finset.sum_apply]
    exact (a j).trans_le (Finset.single_le_sum (f:=fun i => u i j)
      (fun i _ => hu i j) (Finset.mem_univ _))
  · rw [mulVec_sum]
    exact Finset.sum_nonneg fun i _ => b i

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.one_positive
#print axioms Phase.ThreeCalls.positive_scale

