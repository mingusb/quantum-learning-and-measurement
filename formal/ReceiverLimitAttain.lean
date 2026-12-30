import ReceiverLimitFinal

/-!
# Exact lower bound for the best single reading on the proposed waveform
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def benchmark (N : ℕ) (m : ℤ) (δ : ℝ) :=
  (N:ℝ) / (axisScale * highScale) + δ/1200 * (m:ℝ) / axisScale^2

def singleBound (N : ℕ) (m : ℤ) (δ : ℝ) :=
  (991/1000:ℝ)^200 * benchmark N m δ

variable {δ : ℝ} {w : Fit} {p : Pulse} {t : Tick}
variable {ps : List Pulse} {xs : List (List Pulse)} {r : Row} {rs : List Row}

theorem benchmark_low (N : ℕ) (m : ℤ) (δ : ℝ) :
    benchmark N m δ * reference ≤
      (N:ℝ)/axisScale + allowance δ * (m:ℝ) / axisScale^2 := by
  have hp := axisScale_pos
  have ht := reference_pos.trans_le scale_bounds.2
  have he : (N:ℝ) / (axisScale * highScale) * reference ≤ (N:ℝ)/axisScale := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right scale_bounds.2
      (mul_nonneg (Nat.cast_nonneg N) hp.le)]
  rw [benchmark,add_mul,allowance]
  exact add_le_add he (le_of_eq (by ring))

theorem attainable {N : ℕ} {m : ℤ} (hd : 0 ≤ δ) (hs : 0 < singleBound N m δ)
    (hl : ps.length = 200) (he : ps.all Pulse.small = true) (hm : sumMass ps = m)
    (hn : centered (ps.map Pulse.entry) N = true) :
    (singleBound N m δ * reference)^2 ≤
      best (Survey arbitrary (0,0) [field δ ps]) singleTiming.fit := by
  let a := (N:ℝ)/axisScale + allowance δ * (m:ℝ) / axisScale^2
  have hv : singleBound N m δ * reference ≤ transmission (field δ ps)*a := by
    rw [transmission_all,hl,singleBound,mul_assoc]
    exact mul_le_mul_of_nonneg_left (benchmark_low _ _ _) (by positivity)
  have hp := mul_pos hs reference_pos
  have hz : field δ ps ≠ [] := List.ne_nil_of_length_pos (by simp [field,hl])
  refine (pow_le_pow_left₀ hp.le hv 2).trans
    (readout_le_best hz (trial_program δ he) (legal_wave hd he) ?_ (hp.trans_le hv))
  intro d
  rw [trial,centered_rate hn,hm]
  unfold a
  ring

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.benchmark_low
#print axioms QuantumLearning.Receiver.Robust.attainable

