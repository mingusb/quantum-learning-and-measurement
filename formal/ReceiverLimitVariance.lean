import ReceiverLimitFactor

/-!
# A lower bound on the normalized variance at common visibility 0.991
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

variable {δ : ℝ} {w : Fit} {p : Pulse} {t : Tick}
variable {ps : List Pulse} {xs : List (List Pulse)} {r : Row} {rs : List Row}

theorem floor_variance (hp : Envelope w r (old (field δ ps))) :
    portion r * reference^2 ≤ coeff w (field δ ps) ^ 2 := by
  have hl := size_eq hp
  have ht : ps.length = r.n := by simpa [field] using hl
  have hr := (base_pos r.n).le
  have ha : 0 < limit := zero_lt_one.trans_le limit_ge
  have hs : 0 ≤ r.lower := by unfold Row.lower; positivity
  have hh := reference_pos
  rw [portion,← mul_pow,coeff,original,hl,ratio_all,ht]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_mul_eq_mul_div,mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp.small hr) (by positivity)

def counted : List Row → List (List Pulse) → Bool
  | [],[] => true
  | r::rs,ps::xs => decide (sumCost ps = count r) && counted rs xs
  | _,_ => false

theorem five_changes (hw : Window storeFit.center storedRadius w)
    (hd : 0 ≤ δ) (h : xs.flatten.all Pulse.valid = true)
    (hp : List.Forall₂ (Envelope w) rs (grouped (applied δ xs)))
    (hc : counted rs xs = true) :
    offset w (applied δ xs) ≤ δ/1200*(rs.map extra).sum*reference^2 ∧
    (rs.map portion).sum*reference^2 ≤ noise w (applied δ xs) := by
  induction xs generalizing rs with
  | nil =>
    cases hp
    simp [applied,noise,offset]
  | cons ps xs ih =>
    cases hp with
    | @cons r _ rs _ hh hs =>
      rw [counted,Bool.and_eq_true,decide_eq_true_eq] at hc
      rw [List.flatten_cons,List.all_append,Bool.and_eq_true] at h
      obtain ⟨h₁,h₂⟩ := ih h.2 hs hc.2
      have he := slope_cost hw hd h.1 hh hc.1
      have ht := floor_variance hh
      have ho : offset w (applied δ (ps::xs)) = original w (field δ ps) *
          (visibility (field δ ps).length * drift w (field δ ps)) + offset w (applied δ xs) := rfl
      have hn : noise w (applied δ (ps::xs)) =
          coeff w (field δ ps)^2 + noise w (applied δ xs) := rfl
      rw [ho,hn,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
      exact ⟨(add_le_add he h₁).trans_eq (by ring),
        le_trans (le_of_eq (by ring)) (add_le_add ht h₂)⟩

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.floor_variance
#print axioms QuantumLearning.Receiver.Robust.five_changes

