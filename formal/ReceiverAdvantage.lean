import ReceiverCorrected

/-!
# Certified lower bound for the gain in reciprocal variance
-/

noncomputable section
namespace QuantumLearning.Receiver

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem ratio_transfer {u w h L n T : ℕ} {a : ℝ} (hh : 0 < h) (hL : 0 < L)
    (he : a^2 = (n:ℝ)^2 * w^200 / ((h:ℝ)^2 * L))
    (hc : T*u*h^2*L < 10000000000*n^2*w^200) :
    ((T:ℝ)/10000000000) * u < a^2 := by
  have hr : (T:ℝ)*u*h^2*L < 10000000000*(n:ℝ)^2*w^200 := by exact_mod_cast hc
  rw [he,lt_div_iff₀ (by positivity)]
  linarith only [hr]

theorem variance_transfer {a v b u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) (hv : 1 ≤ v*u) (hx : b*u < a^2) :
    b*(1/a^2) < v := by
  have hp : 0 < v := by
    by_contra! ht
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg ht hu)) (zero_lt_one.trans_le hv)
  rw [← mul_div_assoc,mul_one,div_lt_iff₀ (pow_pos ha 2)]
  calc
    _ ≤ b * (v * u) := by simpa using mul_le_mul_of_nonneg_left hv hb.le
    _ = v * (b * u) := by ring
    _ < _ := mul_lt_mul_of_pos_left hx hp

theorem attainable_ratio :
    ∃ a : ℝ, Achieves a ∧ 10427780009/10000000000 * upper < a^2 := by
  obtain ⟨a,ha,hs⟩ := realize_corrected corrected_input corrected_scale corrected_positive
    corrected_center corrected_valid
  have ht := ratio_transfer corrected_scale (cost_pos correctedEntries corrected_scale)
    hs corrected_comparison
  exact ⟨a,ha,by simpa only [Nat.cast_ofNat] using ht⟩

theorem sharp_lower :
    ∃ a : ℝ, Achieves a ∧ ∀ f s, Report template f s → Selective f 1 →
      10427780009/10000000000 * (1/a^2) < s - (f (residual location) 0)^2 := by
  obtain ⟨a,ha,hx⟩ := attainable_ratio
  refine ⟨a,ha,fun f s h hs => ?_⟩
  have hu := template_upper h hs
  rw [one_pow] at hu
  exact variance_transfer ha.1 (by norm_num) (Nat.cast_nonneg _) hu hx

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.ratio_transfer
#print axioms QuantumLearning.Receiver.variance_transfer
#print axioms QuantumLearning.Receiver.attainable_ratio
#print axioms QuantumLearning.Receiver.sharp_lower

