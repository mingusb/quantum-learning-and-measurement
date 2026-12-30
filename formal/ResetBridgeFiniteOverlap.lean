import ResetBridgeFiniteEarly
import ResetBridgeFiniteTaylor

/-!
# Enclosing the coherent branch before the stopping decision
-/

noncomputable section
namespace QuantumLearning.GatePair.Three.FiniteTest

open Set Filter Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

def leftUpper (p t : ℝ) :=
  (1-p)^2 * hiS2^2 + hiK2^2 * hiD * t * (2*(1-p) - loE*t)

def insideUpper (p t : ℝ) :=
  hiD * (1-t) * (2*p - loE*(1-t))

variable {p t : ℝ}

theorem early_tight (h : Domain probe p t) : (entry p t h).earlySq ≤ leftUpper p t := by
  have ht := h.factor.1
  have he := mul_le_mul_of_nonneg_right deficit_second.1 ht
  have hx : 0 ≤ 2*(1-p)-deficit probe*t := by linarith only [h.stop,h.prior.2]
  have hm : 2*(1-p)-deficit probe*t ≤ 2*(1-p)-loE*t := by linarith only [he]
  have hk : 0 ≤ probe.ks 2 := (show 0 ≤ loK2 by norm_num [loK2]).trans cosine2_bounds.1
  have hd := div_nonneg (deficit_nonneg probe) (sq_nonneg probe.θ)
  have hD : 0 ≤ hiD := by norm_num [hiD]
  rw [Candidate.early_identity]
  exact add_le_add (mul_le_mul_of_nonneg_left sine_upper_bounds.2 (sq_nonneg (1-p)))
    (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ hk cosine_upper.2 2) deficit_second.2 hd (sq_nonneg _)) ht)
        hm hx (mul_nonneg (mul_nonneg (sq_nonneg _) hD) ht))

theorem inside_tight (h : Domain probe p t) : (entry p t h).detSq ≤ insideUpper p t := by
  have ht := sub_nonneg.mpr h.factor.2
  have he := mul_le_mul_of_nonneg_right deficit_second.1 ht
  have hx : 0 ≤ 2*p-deficit probe*(1-t) := by linarith only [h.live,h.prior.1]
  have hm : 2*p-deficit probe*(1-t) ≤ 2*p-loE*(1-t) := by linarith only [he]
  have hd : 0 ≤ hiD := by norm_num [hiD]
  rw [Candidate.det_identity]
  exact mul_le_mul (mul_le_mul_of_nonneg_right deficit_second.2 ht) hm hx (mul_nonneg hd ht)

def costLo (p t r : ℝ) := loD * (p+(1-t)*loK) + loS*r
def costHi (p t r : ℝ) := hiD * (p+(1-t)*hiK) + hiS*r

theorem cost_bounds (h : Domain probe p t) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hl : r^2 ≤ insideLower p t) (hu : insideUpper p t ≤ s^2) (hb : hiE*(1-t) ≤ p) :
    costLo p t r ≤ (entry p t h).rawCost ∧ (entry p t h).rawCost ≤ costHi p t s := by
  have hp := h.prior.1
  have ht := sub_nonneg.mpr h.factor.2
  have hr' := Real.le_sqrt_of_sq_le (hl.trans (inside_bounds h hb).1)
  have hs' := Real.sqrt_le_iff.mpr ⟨hs,(inside_tight h).trans hu⟩
  have hk : 0 ≤ loK := by norm_num [loK]
  have hk' := hk.trans cosine_bounds.1
  have hK : 0 ≤ hiK := by norm_num [hiK]
  have hd := div_nonneg (deficit_nonneg probe) (sq_nonneg probe.θ)
  have hD : 0 ≤ hiD := by norm_num [hiD]
  have hs₀ : 0 ≤ loS := by norm_num [loS]
  have hs₁ : 0 ≤ hiS := by norm_num [hiS]
  rw [Candidate.raw_identity]
  exact ⟨add_le_add
      (mul_le_mul deficit_bounds.2.1 (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left cosine_bounds.1 ht)) (by positivity) hd)
      (mul_le_mul sine_ratio_bounds.1 hr' hr (hs₀.trans sine_ratio_bounds.1)),
    add_le_add (mul_le_mul deficit_second.2 (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left cosine_upper.1 ht)) (add_nonneg hp (mul_nonneg ht hk')) hD)
      (mul_le_mul sine_upper_bounds.1 hs' (Real.sqrt_nonneg _) hs₁)⟩

end QuantumLearning.GatePair.Three.FiniteTest

#print axioms QuantumLearning.GatePair.Three.FiniteTest.early_tight
#print axioms QuantumLearning.GatePair.Three.FiniteTest.inside_tight
#print axioms QuantumLearning.GatePair.Three.FiniteTest.cost_bounds

