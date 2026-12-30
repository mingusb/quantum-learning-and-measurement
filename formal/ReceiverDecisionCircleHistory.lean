import ReceiverDecisionCircleMinimax
import DustUniformHistory

/-!
# Motion, contacts and a quantum decision for the same radiation at every epoch
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

open QuantumLearning.Receiver.Grain

theorem same_radiation :
    ∃ R : Sensor (Tape Times) Bool, Lab R ∧
      (∀ z ∈ constantSky, R.law z true = 0) ∧
      (9625/10000)*circularOptimum < secured ∧
      ∀ (last phase : ℝ) (b : ℂ), ‖b‖ = diameter →
      let o := solar (last-finish) phase
      let p := Uniform.experiment last phase
      Radiates o.source o.incident ∧
      (∀ i, received last phase i =
        (inertia/(2*reduced)*duration i.1) • o.incident (sampleTime i)) ∧
      (∀ t ∈ Icc 0 finish, o.epoch+t-o.delay < o.epoch+t ∧ o.epoch+t ≤ last) ∧
      (∀ z ∈ constantSky, 50001/10^73 ≤ average_success R (received last phase) z - 1/2) ∧
      (∃ x v, Trajectory vacuum o.incident finish x v ∧ x 0 = b ∧ v 0 = 0 ∧
        ∀ y u, Trajectory vacuum absent finish y u → y 0 = b → u 0 = 0 →
        (∀ t ∈ Ioc 0 finish, x t ≠ y t) ∧
        3/10^41 ≤ ‖x finish-y finish‖ ∧ ‖x finish-y finish‖ ≤ 228/10^42) ∧
      p.E = o.incident ∧
      (∀ r : ℝ, 0 < r → 6208/10^74 < p.newly r-p.missed r ∧
          p.newly r-p.missed r < 38431/10^73) := by
  obtain ⟨u,hu,he⟩ := diagonals
  refine ⟨_,blind_lab hu.le,fun _ hz => blind_dark hu.le hz,circle_minimax.2.2,?_⟩
  intro last phase b hb o p
  obtain ⟨h1,_,h2,x,v,hx,hxi,hvi,_,h3⟩ := solar_history last phase b hb
  refine ⟨h1,fun _ => rfl,h2,(all_dates _ _ last).mpr (blind_success hu.le he) phase,
    ⟨x,v,hx,hxi,hvi,h3⟩,rfl,fun r hr => ?_⟩
  exact Uniform.band_net o (in_band _ _) hr

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.same_radiation

