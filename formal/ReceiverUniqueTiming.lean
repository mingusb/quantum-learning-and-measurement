import ReceiverOther

/-!
# The specified five lengths beat every different fixed timing
-/

noncomputable section
namespace QuantumLearning.Receiver

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

theorem alternative_value {gs : List (List Panel)} (h : Proper gs)
    (ht : gs.flatten = template) (hh : gs.map List.length ≠ [46,38,33,37,46]) :
    planValue location.center gs ≤ (detourCeiling:ℝ) := by
  have hu := detour_upper h (detour_input.trans ht.symm) detour_all detour_named
    (by rfl) (by rwa [lengths_named])
  rw [detour_end,Nat.cast_add] at hu
  exact le_of_add_le_add_left hu

def Alternative (f : Direction → ℝ → ℝ) (s : ℝ) :=
  ∃ sizes, sizes ≠ [46,38,33,37,46] ∧ TimedFixed (99/100) template sizes f s

theorem alternative_ceiling : Ceiling Alternative location detourCeiling := by
  rintro f s ⟨lens,hl,gs,hg,hs,h⟩ hc
  have hb := alternative_value h.proper hg (by rwa [hs])
  obtain ⟨_,a,hd,hu⟩ := (h.directional location.center).weaken hb
  have he : a = 1 := by simpa [probe] using hd.unique (hc (probe location.center))
  rw [he,one_pow] at hu
  exact hu

theorem alternative_best :
    best Alternative location ≤ precisionAt otherHigh units16 :=
  (alternative_ceiling.best_le (Nat.cast_nonneg _)).trans (to_upper units16_pos detour_scale)

theorem alternative_normalized :
    normalized Alternative location ≤ 19374320143634 / 10000000000000000 := by
  simpa only [otherHigh,units16,Nat.cast_ofNat] using normalized_le units16_pos alternative_best

theorem unique_fixed {lens : List ℕ} (h : lens ≠ [46,38,33,37,46]) :
    best (TimedFixed (99/100) template lens) location < best Five location := by
  have hc : Ceiling (TimedFixed (99/100) template lens) location detourCeiling :=
    fun f s he => alternative_ceiling f s ⟨lens,h,he⟩
  have hu := (hc.best_le (Nat.cast_nonneg _)).trans (to_upper units16_pos detour_scale)
  exact lt_of_le_of_lt hu ((precision_lt units16_pos detour_smaller).trans_le fixed_five.bounds.1)

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.alternative_value
#print axioms QuantumLearning.Receiver.alternative_ceiling
#print axioms QuantumLearning.Receiver.alternative_best
#print axioms QuantumLearning.Receiver.alternative_normalized
#print axioms QuantumLearning.Receiver.unique_fixed

