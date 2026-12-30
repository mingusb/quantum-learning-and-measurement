import ReceiverSkyContactGap
import ReceiverDecisionCircleHistory

/-!
# The same trajectory for displacement and endpoint contact
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver
open MeasureTheory

/-- The trajectory that defines membership in the final disk is the one in
the displacement estimate. A concrete unforced trajectory supplies the
control. Every transverse direction is allowed. -/
theorem track_displacement (last phase : ℝ) {b : ℂ} (hb : ‖b‖ = diameter) :
    let p := Uniform.experiment last phase
    Trajectory vacuum p.E p.T (p.track b) (p.speed b) ∧
    Trajectory vacuum absent p.T (fun _ => b) (fun _ => 0) ∧
    p.track b 0 = b ∧ p.speed b 0 = 0 ∧
    (∀ t ∈ Ioc 0 p.T, p.track b t ≠ b) ∧
    3/10^41 ≤ ‖p.endpoint b - b‖ ∧ ‖p.endpoint b - b‖ ≤ 228/10^42 := by
  intro p
  have c : Trajectory vacuum absent p.T (fun _ => b) (fun _ => 0) := by
    constructor
    · exact fun t _ => hasDerivAt_const t b
    · intro t _
      simpa [vacuum, absent, pull] using hasDerivAt_const t (0 : ℂ)
  obtain ⟨_,_,_,x,v,hx,hi,hv,_,h⟩ := solar_history last phase b hb
  have he := p.agrees hx hi hv
  obtain ⟨hd,hl,hu⟩ := h _ _ c rfl rfl
  have hw : x finish = p.endpoint b := he p.last_time
  refine ⟨(p.motion b).1,c,(p.motion b).2.1,(p.motion b).2.2,?_,?_⟩
  · intro t ht
    rw [← he ⟨ht.1.le,ht.2⟩]
    exact hd t ht
  · rw [← hw]
    exact ⟨hl,hu⟩

/-- Endpoint and any-time counts in the very same set of free trajectories.
The any-time count includes particles already inside the disk at release. -/
theorem endpoint_and_during (last phase : ℝ) {r : ℝ} (hr : 0 < r) :
    let p := Uniform.experiment last phase
    let Δ := Grain.fraction r (p.meets r) - Grain.fraction r (Grain.reference r)
    6208/10^74 < Δ ∧ Δ < 38431/10^73 ∧
    84*10^31*Δ < Grain.fraction r (anyContact p r) - Grain.fraction r (Grain.reference r) ∧
    ∃ z ∈ impact r, r < ‖z‖ ∧ ‖p.endpoint z‖ ≤ r ∧
      ∃ t ∈ Ioc 0 p.T, ‖p.track z t‖ = r ∧ ∀ s ∈ Ico 0 t, r < ‖p.track z s‖ := by
  intro p Δ
  obtain ⟨_,_,_,_,_,_,_,hb,_,_,_,he,hl,hu⟩ := Uniform.epoch_contacts last phase hr
  have heq : Δ = p.newly r - p.missed r := by unfold Δ; rw [hb,he]
  refine ⟨by rw [heq]; exact hl, by rw [heq]; exact hu, ?_, Uniform.crossings (solar (last-finish) phase) (in_band _ _) hr⟩
  unfold Δ
  rw [hb]
  exact (contact_gap last phase hr).2.2.2

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.track_displacement
#print axioms QuantumLearning.Receiver.Decision.Sky.endpoint_and_during
