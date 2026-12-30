import KerrTurnTime

/-!
# Rounding the proper time to the first return at the stated mass
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Timing

open Set Filter Topology
open MeasureTheory
open scoped Real
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

theorem enclose_return {l b B a A lo hi : ℝ} (h : incoming l)
    (hb : turn l ∈ Ioo b B) (hb₀ : 0 ≤ b) (hB : B ≤ 18) (ha₀ : 0 ≤ a)
    (hA : 0 ≤ A) (ha : a^2 ≤ 3800-B) (hA' : 3800-b ≤ A^2)
    (hlo : lo < day * span 1.41421356 b a (18-B) (3/8) 0.7)
    (hhi : day * span 1.41421357 B A (18-b) (1/2) 1 < hi) :
    day * clock l (extent l) ∈ Ioo lo hi := by
  have hs := roots_sum h
  have he : 0 ≤ extent l := Real.sqrt_nonneg _
  have hel : a ≤ extent l := by nlinarith only [he,ha,extent_sq h,hb.2]
  have heu : extent l ≤ A := by nlinarith only [hA,hA',extent_sq h,hb.1]
  obtain ⟨hl,hu⟩ := return_bounds h
  obtain ⟨hj,hj'⟩ := arc_bounds h
  constructor
  · refine hlo.trans_le (mul_le_mul_of_nonneg_left (le_trans ?_ hl) day_pos.le)
    exact span_mono (by norm_num) hb₀ ha₀ (sub_nonneg.mpr hB) (by norm_num) (by norm_num)
      sqrt_two.1 hb.1.le hel (by linarith only [hs,hb.2]) hj
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans hu ?_) day_pos.le) hhi
    exact span_mono (Real.sqrt_nonneg _) (turn_pos h).le he (inner_bounds h).1.le
      (by norm_num) (by linarith only [hj]) sqrt_two.2 hb.2.le heu (by linarith only [hs,hb.1]) hj'

theorem positive_return :
    day * clock 6 (extent 6) ∈ Ioo 54.52188 54.52214 := by
  apply enclose_return (a := 61.5119994) (A := 61.5119995) (.inl rfl) exact_turns.1
  all_goals norm_num [day,span]

theorem negative_return :
    day * clock (-6) (extent (-6)) ∈ Ioo 54.52254 54.52329 := by
  apply enclose_return (a := 61.5222792) (A := 61.5222793) (.inr rfl) exact_turns.2
  all_goals norm_num [day,span]

theorem rounded_returns :
    |day * clock 6 (extent 6) - 54.522| < 0.0005 ∧
    |day * clock (-6) (extent (-6)) - 54.523| < 0.0005 := by
  refine ⟨abs_lt.mpr ⟨?_,?_⟩,abs_lt.mpr ⟨?_,?_⟩⟩
  all_goals linarith only [positive_return.1,positive_return.2,negative_return.1,negative_return.2]

end QuantumLearning.Tidal.Flow.Timing

#print axioms QuantumLearning.Tidal.Flow.Timing.enclose_return
#print axioms QuantumLearning.Tidal.Flow.Timing.positive_return
#print axioms QuantumLearning.Tidal.Flow.Timing.negative_return
#print axioms QuantumLearning.Tidal.Flow.Timing.rounded_returns

