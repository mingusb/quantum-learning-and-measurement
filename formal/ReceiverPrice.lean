import ReceiverGain

/-!
# A strict advantage over compulsory storage, by integer comparison
-/

noncomputable section
namespace QuantumLearning.Receiver

open GuardedPhase

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

theorem gain_pos : 0 < gain :=
  div_pos (div_pos (div_pos (Nat.cast_pos.mpr spread_pos) (by norm_num)) size_pos)
    (normalizer_pos ratios_pos _)

theorem gain_bound :
    (26:ℝ)/25 * upper < gain ^ 2 := by
  have hr : 26*(upper:ℝ)*200^2*199*201^200 < (spread:ℝ)*9801*200^200*25 := by
    exact_mod_cast comparison
  have hx : (26:ℝ)/25 * upper * ((201:ℝ)/200)^200 <
      (spread:ℝ)/200 ^ 2 / costRatio := by
    rw [div_pow, costRatio]
    field_simp
    linarith only [hr]
  have hs : 0 < (spread : ℝ) := Nat.cast_pos.mpr spread_pos
  have hi : (spread / 200 / size : ℝ)^2 = (spread:ℝ)/200 ^ 2 / costRatio := by
    rw [div_pow,div_pow,size_sq]
    have hc := costRatio_pos
    field_simp
  rw [gain,div_pow,hi,lt_div_iff₀ (pow_pos (normalizer_pos ratios_pos _) 2)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left norm_bound (by positivity)) hx

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.gain_pos
#print axioms QuantumLearning.Receiver.gain_bound

