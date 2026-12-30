import ReceiverStabilityCalibrate

/-!
# Uniform precision comparison for every error satisfying the scalar test
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

variable {law : Rule} {q : Fit} {ps : List Sample} {gs : List (List Sample)} {ε : ℝ}
variable {f g : Direction → ℝ → ℝ} {s t : ℝ}

theorem comparison {δ c : ℝ} (hd : 0 ≤ δ) (hl : 0 < kept δ) (hc : 0 ≤ c)
    (hu : c * (penalty*oneRate δ)^2 < (kept δ)^2)
    (w : Fit) (hg : grouped gs = selected) (h : permitted (allowance δ) gs.flatten) :
    c * oneLimit δ gs.flatten ^ 2 * noise w gs < total w gs ^ 2 := by
  have hq := selected_pos w
  have hr := reference_pos
  calc
    _ = c * (oneRate δ * reference)^2 * (noise w gs * ratio gs.flatten ^ 2) := by
      unfold oneLimit
      ring
    _ ≤ c * (oneRate δ * reference)^2 * (planValue w selected * penalty^2) :=
      mul_le_mul_of_nonneg_left (five_noise w hg h) (by positivity)
    _ = (c * (penalty*oneRate δ)^2) * (planValue w selected * reference^2) := by ring
    _ < (kept δ)^2 * (planValue w selected * reference^2) :=
      mul_lt_mul_of_pos_right hu (by positivity)
    _ = (Real.sqrt (planValue w selected) * (kept δ*reference))^2 := by
      rw [mul_pow,Real.sq_sqrt hq.le]
      ring
    _ ≤ total w gs ^ 2 := pow_le_pow_left₀ (by positivity) (signal_lower hd w hg h) 2

theorem improvement {δ c : ℝ} (hd : 0 ≤ δ) (hl : 0 < kept δ) (hc : 0 ≤ c)
    (hu : c * (penalty*oneRate δ)^2 < (kept δ)^2) (w q : Fit)
    (hg : grouped gs = selected) (h : permitted (allowance δ) gs.flatten)
    (hn : old gs.flatten = template) :
    c * best (Survey arbitrary q [gs.flatten]) singleTiming.fit <
      1 / (noise w gs / total w gs ^ 2) := by
  have hp := noise_pos w hg h
  have ht := total_pos hd hl w hg h
  have hb := comparison hd hl hc hu w hg h
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (final_best q h hn) hc)
  rw [div_div_eq_mul_div,one_mul,lt_div_iff₀ hp]
  exact hb

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.comparison
#print axioms QuantumLearning.Receiver.Robust.improvement

