import ReceiverSkyCrossing

/-!
# Crossings on a given pass with and without the incident tide
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Tidal.Flow QuantumLearning.Tidal.Flow.Timing

/-- The contact rule assigns the two Kerr paths at the end of the
exposure. It is an intervention in this model, not a collision solver. -/
def withWave (p : Uniform.Run) (r : ℝ) := crossed (p.meets r) beta

/-- Identical initial positions, zero relative velocity and absent wave. -/
def withoutWave (r : ℝ) := crossed (reference r) beta

/-- The comparison tracks the same position in both experiments. -/
def gained (p : Uniform.Run) (r : ℝ) := withWave p r \ withoutWave r

/-- The reverse change has a different sign in the mass budget. -/
def lost (p : Uniform.Run) (r : ℝ) := withoutWave r \ withWave p r

/-- Timing and fate for a newly captured pair through the compared pass.
The clocks start at the interaction event and measure proper days. -/
theorem capture_on_pass (p : Uniform.Run) {r : ℝ} {z : ℂ} (hz : z ∈ gained p r) :
    r < ‖z‖ ∧ ‖p.endpoint z‖ ≤ r ∧
    (∃ t ∈ Ioc 0 p.T, ‖p.track z t‖ = r ∧ ∀ s ∈ Ico 0 t, r < ‖p.track z s‖) ∧
    TimedCrossing (daughter beta) ∧ TimedCrossing (daughter (-beta)) ∧
    TimedReturn 6 54.522 ∧ TimedReturn (-6) 54.523 ∧
    ¬ hits (pathAt 6) (clock 6 (extent 6)) ∧ ¬ hits (pathAt (-6)) (clock (-6) (extent (-6))) := by
  rw [gained,withWave,withoutWave,(timed_record _).1,(timed_record _).1] at hz
  obtain ⟨a,b,c⟩ := p.newly_cross hz
  obtain ⟨d,e,_,f,g,_⟩ := reported_days
  exact ⟨a,b,c,f,g,d,e,return_misses d.1,return_misses e.1⟩

/-- Gross changes and their signed difference in the same impact disk.
The causal baseline omits the circular Sun and Earth–Moon tide. -/
theorem on_pass (last phase : ℝ) {r : ℝ} (hr : 0 < r) :
    let p := Uniform.experiment last phase
    let g := Grain.fraction r (gained p r)
    let l := Grain.fraction r (lost p r)
    let c := Grain.fraction r (withWave p r)
    Grain.fraction r (withoutWave r) = 1/4 ∧
    323/10^38 < l ∧ l < g ∧ g < 2417/10^38 ∧
    g-l = c - 1/4 ∧ 6208/10^74 < g-l ∧ g-l < 38431/10^73 := by
  intro p g l c
  unfold g l c gained lost withWave withoutWave
  rw [(timed_record _).1,(timed_record _).1]
  obtain ⟨_,_,_,_,_,_,_,h⟩ := Uniform.epoch_contacts last phase hr
  exact h

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.capture_on_pass
#print axioms QuantumLearning.Receiver.Decision.Sky.on_pass
