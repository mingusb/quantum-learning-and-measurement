import ReceiverCoupledCompare

/-!
# A controller chosen before the errors and the visibilities are known
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

variable {δ a c k : ℝ} {w : Fit} {r : Row}
variable {ps : List Sample} {gs : List (List Sample)}
variable {rs : List Row} {K : Row → ℝ}

variable {γ : ℝ}

theorem Test.guarantee (h : Test rs δ c γ K)
    (hw : Window storeFit.center storedRadius w)
    (hm : ∀ v, planValue w selected ≤ planValue v selected)
    (hp : List.Forall₂ (Envelope w) rs selected) :
    improves w δ γ := by
  intro ps q hn he
  obtain ⟨gs,rfl,hg⟩ := selected_groups hn
  rw [← hg] at hp
  have hs := common_bound h.error h.value h.common h.budget hp he
  have ht := lt_of_le_of_lt (mul_nonneg (mul_nonneg h.value reference_pos.le)
    (free_nonneg _ _)) hs
  obtain ⟨f,hf,hy,hz⟩ := calibrated hw hm hg he ht q
  have hu := noise_pos w hg he
  refine ⟨gs,f,_,rfl,selected_sizes hg,hg,hf,hy,hz,div_pos hu (pow_pos ht 2),?_⟩
  rw [div_div_eq_mul_div,one_mul,lt_div_iff₀ hu]
  exact h.compare hp he (total_length hn) q

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.Test.guarantee

