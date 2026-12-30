import ResetBridgeFiniteOverlap

/-!
# Removing the clip and bounding the squared contrast on the continuing branch
-/

noncomputable section
namespace QuantumLearning.GatePair.Three.FiniteTest

open Set Filter Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

def rightLower (p t r s : ℝ) :=
  p^2 * loS^2 + loK^2 * costLo p t r * (2*p-hsq*costHi p t s)
def rightUpper (p t r s : ℝ) :=
  p^2 * hiS^2 + hiK^2 * costHi p t s * (2*p-hsq*costLo p t r)

variable {p t r s : ℝ}

theorem late_bounds (h : Domain probe p t) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hl : r^2 ≤ insideLower p t) (hu : insideUpper p t ≤ s^2) (hb : hiE*(1-t) ≤ p)
    (he : hsq * costHi p t s ≤ p) :
    rightLower p t r s ≤ (entry p t h).lateSq ∧
    (entry p t h).lateSq ≤ rightUpper p t r s := by
  obtain ⟨h₀,h₁⟩ := cost_bounds h hr hs hl hu hb
  let c := entry p t h
  have hp : 0 ≤ p := h.prior.1
  have ht := sub_nonneg.mpr h.factor.2
  have hg : 0 ≤ hsq := by norm_num [hsq]
  have hk : 0 ≤ loK := by norm_num [loK]
  have hd : 0 ≤ loD := by norm_num [loD]
  have hv : 0 ≤ loS := by norm_num [loS]
  have hcost : 0 ≤ costLo p t r := by unfold costLo; positivity
  have hc : 0 ≤ c.rawCost := hcost.trans h₀
  have h' : c.raw = p - hsq*c.rawCost := by
    rw [← square,Candidate.rawCost]
    change c.raw = c.p - c.γ.θ^2*((c.p-c.raw)/c.γ.θ^2)
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 c.positive.ne'),sub_sub_cancel]
  have hr₁ := mul_le_mul_of_nonneg_left h₁ hg
  have hz : 0 ≤ c.raw := h'.symm ▸ sub_nonneg.mpr (hr₁.trans he)
  have hm : 2*p-hsq*costHi p t s ≤ p+c.raw := by
    change hsq * c.rawCost ≤ _ at hr₁
    linarith only [hr₁,h']
  have hn : p+c.raw ≤ 2*p-hsq*costLo p t r := by
    have h2 : hsq * costLo p t r ≤ hsq * c.rawCost := mul_le_mul_of_nonneg_left h₀ hg
    linarith only [h2,h']
  have hx : 0 ≤ 2*p-hsq*costHi p t s := by linarith only [hp,he]
  have hv' := hv.trans sine_ratio_bounds.1
  change _ ≤ c.lateSq ∧ c.lateSq ≤ _
  rw [c.no_clip hz, Candidate.majorant, max_eq_right hz]
  constructor
  · exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv sine_ratio_bounds.1 2)
      (sq_nonneg p)) (mul_le_mul (mul_le_mul (pow_le_pow_left₀ hk cosine_bounds.1 2)
        h₀ hcost (sq_nonneg _)) hm hx (mul_nonneg (sq_nonneg _) hc))
  · exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv' sine_upper_bounds.1 2)
      (sq_nonneg p)) (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (hk.trans cosine_bounds.1)
        cosine_upper.1 2) h₁ hc (sq_nonneg _)) hn (add_nonneg hp hz)
        (mul_nonneg (sq_nonneg _) (hc.trans h₁)))

end QuantumLearning.GatePair.Three.FiniteTest

#print axioms QuantumLearning.GatePair.Three.FiniteTest.late_bounds

