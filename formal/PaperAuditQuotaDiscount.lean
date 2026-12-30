import PaperAuditQuotaMode

/-!
# A binomial law with mean at most the error allowance
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Quota

open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

/-- Discount each error until the new mean fits the quota. -/
theorem discount (n m : ℕ) (hm : 0 < m) {e : ℝ} (he : e ∈ Set.Ioo (0:ℝ) 1) :
    ∃ t ∈ Set.Ioc (0:ℝ) 1, ∃ a ∈ Set.Ioo (0:ℝ) 1,
      a * (1-e+e*t) = e*t ∧ (n:ℝ)*a ≤ m ∧ (t = 1 ∨ (n:ℝ)*a = m) := by
  rcases le_or_gt ((n:ℝ)*e) m with h | h
  · exact ⟨1,⟨by norm_num,le_rfl⟩,e,he,by ring,h,Or.inl rfl⟩
  have hp := he.1
  have hl := he.2
  have hn : (m:ℝ) < n := h.trans_le (mul_le_of_le_one_right (by positivity) hl.le)
  have hn' : (0:ℝ) < n := lt_trans (by positivity) hn
  have hs : 0 < (n:ℝ) - m := sub_pos.mpr hn
  have hp' : 0 < 1-e := sub_pos.mpr hl
  let t := (m:ℝ)*(1-e) / (((n:ℝ)-m)*e)
  have ht : t ∈ Set.Ioc (0:ℝ) 1 := by
    refine ⟨by unfold t; positivity, (div_le_iff₀ (by positivity : (0:ℝ) < (n-m:ℝ)*e)).2 ?_⟩
    linarith only [h]
  have heq : (n:ℝ)*((m:ℝ)/n) = m := by field_simp
  refine ⟨t,ht,(m:ℝ)/n,⟨by positivity,(div_lt_one hn').2 hn⟩,?_,heq.le,Or.inr heq⟩
  unfold t
  field_simp
  ring

theorem tilt_identity {n k : ℕ} (hk : k ≤ n) {t e a : ℝ}
    (h : a * (1-e+e*t) = e*t) :
    mass n a k * (1-e+e*t)^n = t^k * mass n e k := by
  let r := 1-e+e*t
  have h' : (1-a)*r = 1-e := by unfold r; linarith only [h]
  have hs : r^n = r^k * r^(n-k) := by rw [← pow_add, Nat.add_sub_of_le hk]
  change mass n a k * r^n = _
  calc
    _ = (n.choose k : ℝ) * (a*r)^k * ((1-a)*r)^(n-k) := by
      unfold mass
      rw [hs, mul_pow a, mul_pow (1-a)]
      ring
    _ = _ := by rw [show a*r = e*t from h, h', mul_pow]; unfold mass; ring

#print axioms discount
#print axioms tilt_identity
end QuantumLearning.PaperAudit.Quota
