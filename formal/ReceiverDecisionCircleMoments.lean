import ReceiverDecisionCircleSlots

/-!
# The first and third absolute moments of the sampled times
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

open QuantumLearning.Receiver.Grain

theorem duration_total : (∑ i : Times, duration i.1) = 100000 := by
  have h : (∑ i : Tick, (mult i:ℝ)) = 600 := by exact_mod_cast count_all
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,duration,Finset.sum_add_distrib,← Finset.mul_sum,h]
  norm_num

theorem moment_one : (∑ i : Tick, 2*weight i*turn i) = leading := by
  have h : (∑ i : Tick, (mult i:ℝ) * delay i) = 15000000 := by exact_mod_cast count_one
  calc
    _ = (4*base*rate) * ∑ i : Tick, (mult i:ℝ)*delay i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold weight turn
      ring
    _ = _ := by rw [h,leading]; ring

theorem moment_three : (∑ i : Tick, 2*weight i*(turn i)^3) = leading*swing^2/2 := by
  have h : (∑ i : Tick, (mult i:ℝ) * (delay i:ℝ)^3) = 18750000000000000 := by
    exact_mod_cast count_three
  calc
    _ = (16*base*rate^3) * ∑ i : Tick, (mult i:ℝ)*(delay i:ℝ)^3 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold weight turn
      ring
    _ = _ := by rw [h,leading,swing]; ring

def oddMoment := ∑ i : Tick, 2*weight i*Real.sin (turn i)

theorem sine_moment :
    leading*(1-swing^2/12) ≤ oddMoment ∧ oddMoment ≤ leading := by
  constructor
  · have h : leading*(1-swing^2/12) =
        (∑ i : Tick, 2*weight i*turn i) - (∑ i : Tick, 2*weight i*(turn i)^3)/6 := by
      rw [moment_one,moment_three]; ring
    rw [h,Finset.sum_div,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hl := mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube (turn_bounds i).1)
      (show (0:ℝ) ≤ 2*weight i from mul_nonneg (by norm_num) (weight_pos i).le)
    linarith only [hl]
  · rw [← moment_one]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Real.sin_le (turn_bounds i).1) (mul_nonneg (by norm_num) (weight_pos i).le)

theorem sine_range : 5211939/10^40 ≤ oddMoment ∧ oddMoment ≤ 5212113/10^40 := by
  obtain ⟨a,b⟩ := leading_range
  obtain ⟨hl,hu⟩ := sine_moment
  have hr := pow_le_pow_left₀ swing_range.1 swing_range.2 2
  have hh := mul_le_mul_of_nonneg_left hr (le_trans (by norm_num) a)
  exact ⟨by linarith only [hl,hh,a],by linarith only [hu,b]⟩

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.duration_total
#print axioms QuantumLearning.Receiver.Decision.moment_one
#print axioms QuantumLearning.Receiver.Decision.moment_three
#print axioms QuantumLearning.Receiver.Decision.sine_moment
#print axioms QuantumLearning.Receiver.Decision.sine_range

