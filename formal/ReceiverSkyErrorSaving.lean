import ReceiverSkyRecordGap

/-!
# The relative reduction in worst-case error exceeds 32.5 percent
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

theorem memory_saves (P : ℂ → ℝ) (p : ℝ) (h : classicalRecord 3 P)
    (hp : separatesArcs splitFactor P p) :
    1-arcValue splitFactor < (1-0.325)*(1-p) := by
  linarith only [record_gap.1 P p h hp,record_gap.2.2.2.2]

theorem measurable_saving :
    ∃ P, hasThreeUses P ∧ unitProbability P ∧
      separatesArcs splitFactor P (arcValue splitFactor) ∧
      (∀ Q p, hasThreeUses Q → unitProbability Q → separatesArcs splitFactor Q p →
        p ≤ arcValue splitFactor) ∧
      (∀ Q p, classicalRecord 3 Q → separatesArcs splitFactor Q p →
        1-arcValue splitFactor < (1-0.325)*(1-p)) := by
  have hh := quarter_cos
  exact ⟨arcP splitFactor,arc_three _,arc_bounded _,record_gap.2.2.2.1,
    fun Q p ht hu hs => (third_phase_optimum (by linarith) (by linarith) p).mp ⟨Q,ht,hu,hs⟩,
    memory_saves⟩

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.memory_saves
#print axioms QuantumLearning.Receiver.Decision.Sky.measurable_saving
