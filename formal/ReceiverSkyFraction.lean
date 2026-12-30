import ReceiverSkyEstimates

/-!
# A common bound for the exclusive crossings at every receiving date
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Tidal.Flow
open QuantumLearning.Receiver.Grain

lemma windowNumbers (o : Orbit) (ho : o.Band) (Q : Uniform.Run)
    (ht : Q.T = finish) (hf : ∀ t, Q.E t = -o.incident t)
    {r : ℝ} (hr : 0 < r) :
    64615/10^40 < uniqueShare (Uniform.window o ho) Q r ∧
      uniqueShare (Uniform.window o ho) Q r < 48337/10^39 :=
  @numbers_at (Uniform.window o ho) Q ht hf (Uniform.ceiling_size o ho)
    (Uniform.sector_limits o ho) r hr

theorem unique_range (last p : ℝ) {r : ℝ} (hr : 0 < r) :
    64615/10^40 < exclusiveRate last p r ∧ exclusiveRate last p r < 48337/10^39 := by
  unfold exclusiveRate Uniform.experiment
  exact windowNumbers (solar (last-finish) p) (in_band (last-finish) p)
    (Uniform.window (solar (last-finish) (p+π/2)) (in_band (last-finish) (p+π/2))) rfl
    (orbit_reversal (last-finish) p) hr

theorem unique_symmetric (last p : ℝ) {r : ℝ} (hr : 0 < r) :
    uniqueShare (Uniform.experiment last (p+π/2)) (Uniform.experiment last p) r =
       exclusiveRate last p r := by
  unfold exclusiveRate
  exact @twin_same (Uniform.experiment last p) (Uniform.experiment last (p+π/2))
    r (opposite_counts last p hr)
end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.windowNumbers
#print axioms QuantumLearning.Receiver.Decision.Sky.unique_range
#print axioms QuantumLearning.Receiver.Decision.Sky.unique_symmetric
