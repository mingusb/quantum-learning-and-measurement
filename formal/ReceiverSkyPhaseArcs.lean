import ReceiverSkyFolded

/-!
# An upper bound on distinguishing two opposite arcs of a phase
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

def unitProbability (P : ℂ → ℝ) := ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ P z ∧ P z ≤ 1

/-- P is the probability of assigning the positive-real arc. Both inputs
may vary independently. The bound is required even on the worst pair. -/
def separatesArcs (a : ℝ) (P : ℂ → ℝ) (p : ℝ) :=
  ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → a ≤ z.re → w.re ≤ -a →
    p ≤ (P z + (1-P w))/2

theorem unit_shadow {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z.re = x := by
  refine ⟨⟨x,Real.sqrt (1-x^2)⟩,?_,rfl⟩
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  change x*x+Real.sqrt (1-x^2)*Real.sqrt (1-x^2) = 1^2
  rw [← pow_two,← pow_two,Real.sq_sqrt (by nlinarith)]
  ring

theorem folded_upper {P : ℂ → ℝ} (hp : unitProbability P) (z : ℂ) (hz : ‖z‖ = 1) :
    folded P z ≤ 1 := by
  have hc := (Complex.norm_conj z).trans hz
  unfold folded
  linarith only [(hp z hz).2,(hp (conj z) hc).2,(hp (-z) ((norm_neg _).trans hz)).1,
    (hp (-(conj z)) ((norm_neg _).trans hc)).1]

theorem folded_lower {a p : ℝ} {P : ℂ → ℝ} (hp : separatesArcs a P p)
    (z : ℂ) (hz : ‖z‖ = 1) (ha : a ≤ z.re) : 2*p-1 ≤ folded P z := by
  have hc := (Complex.norm_conj z).trans hz
  have h (x : ℂ) (hu : ‖x‖ = 1) (ht : a ≤ x.re) :=
    hp x (-x) hu ((norm_neg x).trans hu) ht (by rw [Complex.neg_re]; exact neg_le_neg ht)
  unfold folded
  linarith only [h z hz ha,h (conj z) hc (by rwa [Complex.conj_re])]

theorem arc_upper {P : ℂ → ℝ} {a p : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1)
    (hb : unitProbability P) (hc : cubeShadow P) (hp : separatesArcs a P p) :
    p ≤ (1+ripple (crest a) a)/2 := by
  obtain ⟨c,d,h⟩ := hc
  have hl (x : ℝ) (hx : a ≤ x) (ht : x ≤ 1) : 2*p-1 ≤ c*x+d*x^3 := by
    obtain ⟨z,hz,he⟩ := unit_shadow (ha.trans hx) ht
    have hm := folded_lower hp z hz (hx.trans_eq he.symm)
    rwa [h z hz,he] at hm
  obtain ⟨_,hc,hc'⟩ := crest_range ha hu
  obtain ⟨z,hz,he⟩ := unit_shadow (ha.trans hc) hc'
  have hm := folded_upper hb z hz
  rw [h z hz,he] at hm
  linarith only [best_cubic ha hu (hl a le_rfl hu) (hl 1 hu le_rfl) hm]

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.unit_shadow
#print axioms QuantumLearning.Receiver.Decision.Sky.folded_upper
#print axioms QuantumLearning.Receiver.Decision.Sky.folded_lower
#print axioms QuantumLearning.Receiver.Decision.Sky.arc_upper
