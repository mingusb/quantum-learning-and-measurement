import ReceiverStabilityReport

/-!
# An upper bound on every nominal single-block slope at the certified reading
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def low : ℝ := 19374323069058/10^16
def high : ℝ := 7609304129055/10^16

theorem one_witness {a : Timing} {n : ℕ} (h : a.valid = true) (hl : a.sizes = [n]) :
    ∃ e : Estimate, e.good a.fit a.discount template = true ∧
      (e.amount:ℝ) ≤ precisionAt a.hi units16 := by
  simp only [Timing.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,h5⟩,h6⟩,_⟩,h8⟩,_⟩,_⟩,h11⟩ := h
  have hu := to_upper units16_pos h11
  have hg : planGroups a.batches = [template] := by
    have h0 := (input_flatten a.batches).trans h5
    have h1 : (planGroups a.batches).map List.length = [n] := h6.trans hl
    revert h0 h1
    generalize planGroups a.batches = xs
    intro hx hs
    cases xs with
    | nil => contradiction
    | cons p ps =>
      rw [List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at hs
      rw [hs.2] at hx ⊢
      simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hx
      rw [hx]
  rw [hg] at h8
  generalize a.estimates = es at h8 hu
  cases es with
  | nil => contradiction
  | cons e es =>
    rw [fits,Bool.and_eq_true] at h8
    refine ⟨e,h8.1,le_trans ?_ hu⟩
    simp only [invoice,List.map_cons,List.sum_cons,Nat.cast_add]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem estimate_one {y : Direction → ℝ} (h : Settings template y) :
    |visibility template.length * y (residual singleTiming.fit)| ≤ high*reference := by
  obtain ⟨e,he,hu⟩ := one_witness single_valid (n := 200) rfl
  have hb := (Estimate.bound h he).trans hu
  have hv : singleTiming.discount = 99 := rfl
  have hh : singleTiming.hi = 7609304129055 := rfl
  rw [hv,precisionAt,hh] at hb
  norm_num only [units16,Nat.cast_ofNat] at hb
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num [high]) reference_pos.le)
  rw [sq_abs,visibility,high]
  convert hb using 1
  ring

theorem five_lower (w : Fit) : (low*reference)^2 ≤ planValue w selected := by
  apply le_trans _ (selected_lower w)
  rw [precisionAt,low]
  norm_num only [fiveLow,units16,Nat.cast_ofNat]
  exact le_of_eq (by ring)

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.one_witness
#print axioms QuantumLearning.Receiver.Robust.estimate_one
#print axioms QuantumLearning.Receiver.Robust.five_lower

