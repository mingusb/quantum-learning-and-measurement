import ReceiverStabilityTicket
import ReceiverStabilityRatio

/-!
# Bounding the final readout when its orientations may be chosen anew
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

variable {law : Rule} {q : Fit} {ps : List Sample} {gs : List (List Sample)} {ε : ℝ}
variable {f g : Direction → ℝ → ℝ} {s t : ℝ}

def allowance (δ : ℝ) := δ * reference / 1200

def counter (q : Fit) : Direction :=
  ⟨1,-(singleTiming.fit.x:ℝ)-q.1,-(singleTiming.fit.y:ℝ)-q.2⟩

def oneRate (δ : ℝ) := high + visibility 200 * δ

def oneLimit (δ : ℝ) (ps : List Sample) := ratio ps * (oneRate δ * reference)

theorem counter_shift (q : Fit) : shift q (counter q) = residual singleTiming.fit := by
  simp [shift,counter,residual]

theorem rate_pos {δ : ℝ} (h : 0 ≤ δ) : 0 < oneRate δ :=
  add_pos_of_pos_of_nonneg (by norm_num [high]) (mul_nonneg (base_pos _).le h)

theorem estimate_changed {δ : ℝ} (h : permitted (allowance δ) ps)
    (hn : old ps = template) {y : Direction → ℝ} (hy : Program law q ps y) :
    |transmission ps * y (counter q)| ≤ oneLimit δ ps := by
  obtain ⟨y₀,e,h0,he,hd⟩ := hy.approximate h
  have hl := total_length hn
  have ht : template.length = 200 := by rw [← hn,old_length,hl]
  rw [hn] at h0
  have hp := estimate_one h0
  rw [ht] at hp
  rw [hl] at he
  have hr : |e| ≤ δ*reference := by
    unfold allowance at he
    norm_num only [Nat.cast_ofNat] at he
    linarith only [he]
  have hv := mul_le_mul_of_nonneg_left hr (base_pos 200).le
  rw [transmit,hl,mul_assoc,abs_mul,abs_of_pos (ratio_pos h),oneLimit]
  apply mul_le_mul_of_nonneg_left _ (ratio_pos h).le
  rw [hd,counter_shift,show (counter q).signal = 1 from rfl,one_mul,mul_add]
  apply (abs_add_le _ _).trans
  rw [abs_mul _ e,abs_of_pos (base_pos 200),oneRate]
  linarith only [hp,hv]

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.counter_shift
#print axioms QuantumLearning.Receiver.Robust.rate_pos
#print axioms QuantumLearning.Receiver.Robust.estimate_changed

