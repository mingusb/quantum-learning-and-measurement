import KerrReciprocalRoot

/-!
# A pair of elementary bounds for the regularized turning trajectory
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Timing

open Set Filter Topology
open MeasureTheory
open scoped Real
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

def comparison (l k x : ℝ) :=
  Real.sqrt 2 * (swing l x + inner l / 2 + k * inner l ^ 2 / swing l x)

variable {l : ℝ}

theorem roots_sum (h : incoming l) : turn l + inner l = 18 := by
  rcases h with rfl|rfl <;> unfold turn inner <;> ring

theorem inner_bounds (h : incoming l) : 0 < inner l ∧ inner l < 3 := by
  have hs := roots_sum h
  have ht : turn l < 17 := by
    rcases h with rfl|rfl
    · linarith only [exact_turns.1.2]
    · linarith only [exact_turns.2.2]
  exact ⟨by linarith only [ht,hs],(roots_order h).1⟩

theorem ratio_bounds (h : incoming l) (x : ℝ) :
    0 ≤ inner l / swing l x ∧ inner l / swing l x ≤ 1/5 := by
  have hr := (swing_pos h x).1
  refine ⟨div_nonneg (inner_bounds h).1.le hr.le,(div_le_iff₀ hr).mpr ?_⟩
  unfold swing
  linarith only [(inner_bounds h).2,(roots_order h).2.2.1,sq_nonneg x]

theorem swing_weight (h : incoming l) (x : ℝ) :
    weight l x = Real.sqrt 2 * swing l x * amp (inner l / swing l x) := by
  obtain ⟨hr,hd⟩ := swing_pos h x
  have hy : inner l / swing l x < 1 := by linarith only [(ratio_bounds h x).2]
  have ha : 0 ≤ amp (inner l / swing l x) := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ (weight_pos h x).le (by positivity)).mp
  unfold weight
  rw [Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt (by norm_num),amp_sq hy]
  rw [show 1-inner l/swing l x = (swing l x-inner l)/swing l x by field_simp]
  field_simp

theorem comparison_form (h : incoming l) (k x : ℝ) :
    comparison l k x = Real.sqrt 2 * swing l x * approxRoot k (inner l / swing l x) := by
  have hr := (swing_pos h x).1
  unfold comparison approxRoot
  field_simp

theorem swing_bounds (h : incoming l) (x : ℝ) :
    comparison l (3/8) x ≤ weight l x ∧ weight l x ≤ comparison l (1/2) x := by
  rw [swing_weight h,comparison_form h,comparison_form h]
  have hp := (swing_pos h x).1
  obtain ⟨ha,hb⟩ := ratio_bounds h x
  obtain ⟨hc,hd⟩ := scatter_root ha hb
  exact ⟨mul_le_mul_of_nonneg_left hc (by positivity),mul_le_mul_of_nonneg_left hd (by positivity)⟩

end QuantumLearning.Tidal.Flow.Timing

#print axioms QuantumLearning.Tidal.Flow.Timing.roots_sum
#print axioms QuantumLearning.Tidal.Flow.Timing.inner_bounds
#print axioms QuantumLearning.Tidal.Flow.Timing.ratio_bounds
#print axioms QuantumLearning.Tidal.Flow.Timing.swing_weight
#print axioms QuantumLearning.Tidal.Flow.Timing.comparison_form
#print axioms QuantumLearning.Tidal.Flow.Timing.swing_bounds

