import PaperAuditQuotaDiscount

/-!
# A uniform bound for any error allowance
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Quota

open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

variable {n m : ℕ} {a e t x : ℝ}

theorem covered_mode (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hq : (n:ℝ)*a ≤ m) (heq : t = 1 ∨ (n:ℝ)*a = m) :
    ∃ k ≤ n, k ≤ m ∧ t^k = t^m ∧ 1 ≤ Real.sqrt (12 * m + 1) * mass n a k := by
  obtain ⟨k,hk,hmode,hl,hu⟩ := mode n ha
  have hkm : k ≤ m := by
    have hk' : (k:ℝ) < (m:ℝ)+1 := by linarith only [hl,hq,ha.2]
    have : k < m+1 := by exact_mod_cast hk'
    omega
  refine ⟨k,hk,hkm,?_,?_⟩
  · rcases heq with rfl|he
    · simp
    · have hm' : (m:ℝ) < (k:ℝ)+1 := by linarith only [he,hu,ha.1]
      have : m < k+1 := by exact_mod_cast hm'
      rw [show k = m by omega]
  · apply atom_sqrt (mass_total n a) (M:=mass n a k) _ (mass_pos ha hk).le (by positivity)
    · rw [mass_variance]
      have := ha.1
      exact (mul_le_of_le_one_right (by positivity) (by linarith only [this] : 1-a ≤ 1)).trans hq
    · intro i hi
      exact ⟨mass_nonneg ⟨ha.1.le,ha.2.le⟩ _ _, hmode i (by omega)⟩

/-- The discounted upper bound costs at most a factor depending on the
quota, uniformly in the entire list size. Only one term of the binomial
tail is needed. No independence is assumed of the competing errors. -/
theorem comparison (hm : 0 < m) (he : e ∈ Set.Ioo (0:ℝ) 1)
    (hu : ∀ v ∈ Set.Ioc (0:ℝ) 1, v^m * x ≤ (1-e+e*v)^n) :
    ∃ k ≤ n, k ≤ m ∧ x ≤ Real.sqrt (12 * m + 1) * mass n e k := by
  obtain ⟨v,hv,a,ha,h,av,hv'⟩ := discount n m hm he
  obtain ⟨k,hk,hkm,heq,hb⟩ := covered_mode ha av hv'
  refine ⟨k,hk,hkm,?_⟩
  have hcost : 0 < 1-e+e*v :=
    add_pos (sub_pos.mpr he.2) (mul_pos he.1 hv.1)
  apply le_of_mul_le_mul_left _ (pow_pos hv.1 m)
  calc
    _ ≤ (1-e+e*v)^n := hu _ hv
    _ ≤ Real.sqrt (12*m+1) * mass n a k * (1-e+e*v)^n :=
      le_mul_of_one_le_left (pow_nonneg hcost.le n) hb
    _ = _ := by
      rw [mul_assoc, tilt_identity hk h, heq]
      ring

#print axioms covered_mode
#print axioms comparison
end QuantumLearning.PaperAudit.Quota
