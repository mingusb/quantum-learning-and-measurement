import WordSelectionPriceBound

/-!
# The scaled amplitude bound holds even when the schedule only approximates the maximum
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open WordContour WordArms

variable {ι Ω : Type} [Fintype Ω] {slots : Ω → Finset ι} {α r : ℝ}
  {k : ι → ℝ} {p : Ω → ℝ}

theorem scaled_products (ha : α ∈ Icc (0:ℝ) 1) (hr : 0 < r) (w : ℂ)
    (hk : ∀ i, 0 ≤ k i) (hc : ∀ a, α * ∑ i ∈ slots a, k i ≤ 31/20)
    (hp : ∀ a, 0 ≤ p a) (hn : ∑ a, p a = 1) :
    ∑ a, p a * ∏ i ∈ slots a, (1 + angular r ((↑(α*r) : ℂ)*w) * k i) ≤
      Real.exp (max (‖w‖^2) |w.im| * (31/20)) := by
  have ht := scaled_angle ha hr w
  have hu := (sq_nonneg ‖w‖).trans (le_max_left _ |w.im|)
  have hh (a : Ω) : ∑ i ∈ slots a, α * k i ≤ 31/20 := by
    rw [← Finset.mul_sum]
    exact hc a
  refine le_trans ?_ (weighted_products hu (fun i => mul_nonneg ha.1 (hk i)) hh hp hn)
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun i _ => add_nonneg zero_le_one
      (mul_nonneg (angular_nonneg _ _) (hk i))) fun i _ => ?_) (hp a)
  rw [← mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (hk i))

end QuantumLearning.WordSelection

#print axioms QuantumLearning.WordSelection.scaled_products

