import LearnBridgeBandGeometry

/-!
# A uniform trace tail outside the measured frequency frame
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Bands

variable {j J K : ℕ} {σ B A L ε δ C : ℝ} {S : Finset ℤ}
  {P Q : Spectrum ι M}

theorem geom_tail (J N : ℕ) :
    ∑ j ∈ range N, C / dyad (J+1+j) σ = (C / dyad (J+1) σ) *
      ∑ j ∈ range N, 1 / dyad j σ := by
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [dyad_mul,div_mul_eq_div_mul_one_div]

theorem frame_diff (J N : ℕ) (f : ℤ → ℝ) :
    ∑ n ∈ frame (J+N) \ frame J, f n =
      ∑ j ∈ range N, ∑ n ∈ shell (J+1+j), f n := by
  rw [sum_sdiff_eq_sub (frame_mono (Nat.le_add_right J N)),frame_sum,frame_sum,
    show J+N+1=J+1+N by omega,sum_range_add,add_sub_cancel_left]

theorem Grouped.tail (h : Grouped P σ C) (hs : 0 < σ) (hC : 0 ≤ C)
    (J : ℕ) (hS : ∀ n ∈ S, n ∉ frame J) :
    ∑ n ∈ S, P.power n ≤ C * geom σ / dyad J σ := by
  obtain ⟨K,hK,he⟩ := encloses S J
  obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le hK
  have h₁ : S ⊆ frame (J+N) \ frame J := fun n hn => mem_sdiff.mpr ⟨he hn,hS n hn⟩
  refine (sum_le_sum_of_subset_of_nonneg h₁ (fun i _ _ => P.power_nonneg i)).trans ?_
  rw [frame_diff]
  refine (sum_le_sum fun _ _ => h.power _).trans ?_
  change (∑ j ∈ range N, C/dyad (J+1+j) σ) ≤ _
  rw [geom_tail]
  refine (mul_le_mul_of_nonneg_left (geom_sum N hs)
    (div_nonneg hC (dyad_pos _ _).le)).trans ?_
  rw [← mul_div_right_comm]
  exact div_le_div_of_nonneg_left (mul_nonneg hC (geom_pos hs).le) (dyad_pos _ _)
    (dyad_mono (Nat.le_succ _) hs.le)

theorem sum_pow_bound (f : ℤ → ℝ) (h : ∀ n, 0 ≤ f n) (S : Finset ℤ) :
    ∑ n ∈ S, f n ^ 4 ≤ (∑ n ∈ S, f n)^4 := by
  rw [show (∑ n ∈ S, f n)^4 = (∑ n ∈ S, f n) * (∑ n ∈ S, f n)^3 by ring,sum_mul]
  refine sum_le_sum fun n hn => ?_
  rw [show f n ^ 4 = f n * f n ^ 3 by ring]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (h n) (single_le_sum (fun i _ => h i) hn) _) (h n)

theorem Grouped.tail_four (h : Grouped P σ C) (hs : 0 < σ) (hC : 0 ≤ C)
    (J : ℕ) (hS : ∀ n ∈ S, n ∉ frame J) (i j : ι) :
    ∑ n ∈ S, ‖P.mode i j n‖^4 ≤ (C * geom σ / dyad J σ)^4 := by
  exact (sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (P.mode_le i j n) 4).trans
    ((sum_pow_bound _ P.power_nonneg S).trans (pow_le_pow_left₀
      (sum_nonneg fun n _ => P.power_nonneg n) (h.tail hs hC _ hS) _))

#print axioms Grouped.tail
#print axioms Grouped.tail_four

end Bands
end QuantumLearning.Stationary
