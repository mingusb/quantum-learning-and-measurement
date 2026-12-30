import ReceiverDecisionKeptLottery

/-!
# The unknown phase at a specified receiving date with intermediate measurements
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver.Grain

def guaranteed (last : ℝ) := {b : ℝ | ∃ R : Sensor (Tape Times) Bool, Kept R ∧
  ∀ p, ∀ x ∈ constantSky, b ≤ average_success R (received last p) x - 1/2}

theorem no_phase_choice (last : ℝ) (b : ℝ) (h : b ∈ guaranteed last) :
    2*b ≤ Real.sin (separation (circular 0) constantSky)^2 := by
  obtain ⟨R,hR,hb⟩ := h
  have h' := (all_dates R b last).mp hb
  have hp : ∀ x ∈ constantSky, b+1/2 ≤ random_sign R (circular 0) x := by
    intro x hx
    have h₁ := h' 0 x hx
    have h₂ := h' (0+π) x hx
    rw [antipodal] at h₂
    unfold random_sign
    linarith only [h₁,h₂]
  have he := kept_upper hR hp
  unfold signOdds at he
  linarith only [he]

theorem circle_at_date (last : ℝ) :
    secured ∈ guaranteed last ∧
    50001/10^73 ≤ sSup (guaranteed last) ∧ sSup (guaranteed last) < 5195/10^72 ∧
    (9625/10000)*sSup (guaranteed last) < secured := by
  have hw : secured ∈ guaranteed last := by
    obtain ⟨R,hr,h⟩ := secured_in
    exact ⟨R,include_lab hr,(all_dates R secured last).mpr h⟩
  have hb : ∀ b ∈ guaranteed last, b ≤ (10193/10^38)^2/2 := by
    intro b h
    obtain ⟨hn,hp⟩ := angle_range (circular 0) constantSky
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hn (by linarith only [hp,Real.pi_pos])
    have hu := pow_le_pow_left₀ hs ((Real.sin_le hn).trans opposition_bound) 2
    linarith only [hu,no_phase_choice last b h]
  have hc := csSup_le ⟨_,hw⟩ hb
  refine ⟨hw,le_csSup ⟨_,hb⟩ hw,?_,?_⟩
  · linarith only [hc]
  · unfold secured
    linarith only [hc]

end QuantumLearning.Receiver.Decision.Confined

#print axioms QuantumLearning.Receiver.Decision.Confined.no_phase_choice
#print axioms QuantumLearning.Receiver.Decision.Confined.circle_at_date

