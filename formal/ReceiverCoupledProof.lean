import ReceiverCoupledRows

/-!
# From the integer inequalities to all positions of the nominal fitted background
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

variable {δ a c k : ℝ} {w : Fit} {r : Row}
variable {ps : List Sample} {gs : List (List Sample)}

theorem envelope {es : List Cell} (hw : Window storeFit.center storedRadius w)
    (h : accepted r es = true) : Envelope w r (es.map Cell.data) := by
  simp only [accepted,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl,ha⟩,hb⟩,hc⟩ := h
  have ht : (r.lo:ℝ)*highScale + denominator*(6*es.length*pad) ≤
      denominator*(sumRadii es:ℝ) := by exact_mod_cast hb
  have hu : (denominator:ℝ)*(sumRadii es+6*es.length*pad) ≤
      r.hi*(lowScale:ℝ) := by exact_mod_cast hc
  norm_num only [denominator,Nat.cast_pow,Nat.cast_ofNat] at ht hu
  obtain ⟨hf,hg⟩ := sum_length hw ha
  refine ⟨by rw [List.length_map,hl],?_,?_,?_⟩
  · rw [Row.lower]
    linarith only [hf,ht,mul_le_mul_of_nonneg_left scale_bounds.2 (Nat.cast_nonneg r.lo)]
  · rw [Row.upper]
    linarith only [hg,hu,mul_le_mul_of_nonneg_left scale_bounds.1 (Nat.cast_nonneg r.hi)]
  · intro p hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    exact (sample_length hw (List.all_eq_true.mp ha e he)).2.2

def check : List Row → List (List Cell) → Bool
  | [],[] => true
  | r::rs,es::xs => accepted r es && check rs xs
  | _,_ => false

theorem all_rows {rs : List Row} {xs : List (List Cell)}
    (hw : Window storeFit.center storedRadius w) (h : check rs xs = true) :
    List.Forall₂ (Envelope w) rs (xs.map (List.map Cell.data)) := by
  induction rs generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .nil
    | cons => contradiction
  | cons r rs ih =>
    cases xs with
    | nil => contradiction
    | cons es xs =>
      rw [check,Bool.and_eq_true] at h
      exact .cons (envelope hw h.1) (ih h.2)

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.envelope
#print axioms QuantumLearning.Receiver.Robust.all_rows

