import ResetBridgeFiniteAngle

/-!
# Bounds on the two squared overlaps before the final rotation
-/

noncomputable section
namespace QuantumLearning.GatePair.Three.FiniteTest

open Set Filter Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

def entry (p t : ℝ) (h : Domain probe p t) : Candidate :=
  ⟨probe,by norm_num [probe],p,t,h⟩

def leftLower (p t : ℝ) :=
  (1-p)^2 * loS2^2 + loK2^2 * loD * t * (2*(1-p) - hiE*t)

def insideLower (p t : ℝ) :=
  loD * (1-t) * (2*p - hiE*(1-t))

variable {p t : ℝ}

lemma feasible (hp : p ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (ha : hiE*t ≤ 1-p) (hb : hiE*(1-t) ≤ p) : Domain probe p t :=
  ⟨hp,ht,(mul_le_mul_of_nonneg_right deficit_bounds.1 ht.1).trans ha,
    (mul_le_mul_of_nonneg_right deficit_bounds.1 (sub_nonneg.mpr ht.2)).trans hb⟩

theorem early_bounds (h : Domain probe p t) (ha : hiE*t ≤ 1-p) :
    leftLower p t ≤ (entry p t h).earlySq ∧ (entry p t h).earlySq ≤ 4*(1-p)^2+(1-p)*t := by
  let k := probe.ks 2
  let d := deficit probe / probe.θ^2
  have hk : loK2 ≤ k := cosine2_bounds.1
  have hk' : k ≤ 1 := cosine2_bounds.2
  have hd : loD ≤ d := deficit_bounds.2.1
  have hd' : d ≤ 1/2 := deficit_bounds.2.2
  have hK : 0 ≤ loK2 := by norm_num [loK2]
  have hD : 0 ≤ loD := by norm_num [loD]
  have ht := h.factor.1
  have hA := sub_nonneg.mpr h.prior.2
  have he := mul_le_mul_of_nonneg_right deficit_bounds.1 ht
  have h0 := mul_nonneg (deficit_nonneg probe) ht
  have hx : 0 ≤ 2*(1-p)-hiE*t := by linarith only [ha,hA]
  have hm : 2*(1-p)-hiE*t ≤ 2*(1-p)-deficit probe*t := by linarith only [he]
  have hm' : 2*(1-p)-deficit probe*t ≤ 2*(1-p) := sub_le_self _ h0
  rw [Candidate.early_identity]
  change leftLower p t ≤ (1-p)^2*((1-k^2)/probe.θ^2)+k^2*d*t*(2*(1-p)-deficit probe*t) ∧
    (1-p)^2*((1-k^2)/probe.θ^2)+k^2*d*t*(2*(1-p)-deficit probe*t) ≤ _
  constructor
  · unfold leftLower
    exact add_le_add (mul_le_mul_of_nonneg_left double_sine_bounds.1 (sq_nonneg _))
      (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ hK hk 2) hd hD (sq_nonneg _)) ht) hm hx
        (mul_nonneg (mul_nonneg (sq_nonneg _) (hD.trans hd)) ht))
  · have bb := mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (hK.trans hk) hk' 2) hd' (hD.trans hd) (sq_nonneg _)) ht)
        hm' (hx.trans hm) (by positivity)
    exact (add_le_add (mul_le_mul_of_nonneg_left double_sine_bounds.2 (sq_nonneg (1-p))) bb).trans_eq
      (by ring)

theorem inside_bounds (h : Domain probe p t) (hb : hiE*(1-t) ≤ p) :
    insideLower p t ≤ (entry p t h).detSq ∧ (entry p t h).detSq ≤ p*(1-t) := by
  have hp := h.prior.1
  have ht := sub_nonneg.mpr h.factor.2
  have he := mul_le_mul_of_nonneg_right deficit_bounds.1 ht
  have h0 := mul_nonneg (deficit_nonneg probe) ht
  have hs : 0 ≤ 2*p-hiE*(1-t) := by linarith only [hp,hb]
  have hd : 0 ≤ loD := by norm_num [loD]
  have hm : 2*p-hiE*(1-t) ≤ 2*p-deficit probe*(1-t) := by linarith only [he]
  rw [Candidate.det_identity]
  constructor
  · exact mul_le_mul (mul_le_mul_of_nonneg_right deficit_bounds.2.1 ht) hm hs
      (mul_nonneg (hd.trans deficit_bounds.2.1) ht)
  · exact (mul_le_mul (mul_le_mul_of_nonneg_right deficit_bounds.2.2 ht)
      (sub_le_self (2*p) h0) (hs.trans hm) (by positivity)).trans_eq (by ring)

end QuantumLearning.GatePair.Three.FiniteTest

#print axioms QuantumLearning.GatePair.Three.FiniteTest.feasible
#print axioms QuantumLearning.GatePair.Three.FiniteTest.early_bounds
#print axioms QuantumLearning.GatePair.Three.FiniteTest.inside_bounds

